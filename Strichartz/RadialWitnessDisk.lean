module

public import Strichartz.SixProbe
import all Strichartz.SixProbe
public import Strichartz.ProjectFactorWidth
import all Strichartz.ProjectFactorWidth
public import Strichartz.RadialNextGeometry
import all Strichartz.RadialNextGeometry

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Physical planar radial Gaussian disks

The disk is a family of actual `PlaneH` vectors. Its width, norm and
pointwise generating function are proved from the Gaussian integral.
In particular these are not assumptions about abstract radial data. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe
open Gauss

/-- A unit centered tilt has the exact quadratic width, including phase. -/
theorem unit_probe_width {p : PlaneH} {a : ℂ} {y : Plane₂}
    {A B C : ℂ} {L : Plane₂ →L[ℝ] ℂ}
    (hp : Width a p) (h : centered p a.re y) (hA : 0 < a.re-2*A.re)
    (hn : ‖C • probe p y L A B‖ = 1) :
    Width (a-2*A) (C • probe p y L A B) := by
  have hC : C ≠ 0 := by intro he; simp [he] at hn
  refine ⟨hn,?_,?_⟩
  · simpa [Complex.mul_re] using hA
  · have he := probe_ae (mem_tilt h hp.2.1 hA B L)
    obtain ⟨_,_,D,M,hD,hm⟩ := hp
    let R := Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ Plane₂ y)
    refine ⟨C * D * Complex.exp (A*(↑‖y‖:ℂ)^2 - B*L y),
      M + B • L - (2*A) • R,
      mul_ne_zero (mul_ne_zero hC hD) (Complex.exp_ne_zero _),?_⟩
    filter_upwards [Lp.coeFn_smul C (probe p y L A B),he,hm] with x hx hu hm'
    rw [hx,Pi.smul_apply,smul_eq_mul]
    rw [hu,tilt,hm',map_sub,← Complex.ofReal_pow ‖x-y‖,norm_sub_sq_real,real_inner_comm y x]
    simp only [_root_.sub_apply,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul,show R x = (↑⟪y,x⟫_ℝ:ℂ) from rfl,
      mul_assoc,← Complex.exp_add]
    congr 3
    push_cast
    ring

namespace RadialWitness

def direction : Direction := ⟨0,0,-1,by norm_num⟩
def disk (p : PlaneH) (r : ℝ) (y : Plane₂) (z : ℂ) : PlaneH :=
  direction.K p r y z

@[simp] theorem direction_Q (z : ℂ) : direction.Q z = -z := by
  simp [direction,Direction.Q,quad,Direction.c]

@[simp] theorem direction_A (r : ℝ) (z : ℂ) :
    direction.A r z = -(r:ℂ)*z/(1-z) := by
  simp [Direction.A,div_eq_mul_inv,sub_eq_add_neg,mul_assoc]

@[simp] theorem direction_C (z : ℂ) : direction.C z = (1-z)⁻¹ := by
  rw [Direction.C,direction_Q]
  simp [Direction.c,direction,sub_eq_add_neg]

@[simp] theorem direction_line (r : ℝ) : line r direction.u direction.v = 0 := by
  ext x
  rw [line_apply]
  simp [direction]

theorem disk_zero (p : PlaneH) (r : ℝ) (y : Plane₂) : disk p r y 0 = p :=
  direction.zero_K p r y

theorem disk_norm_sq {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖disk p r y z‖^2 = (1-‖z‖^2)⁻¹ := by
  have hn := direction.norm h hr hz
  rw [direction_Q,norm_neg] at hn
  simpa [disk,exponent,Direction.c,direction] using hn

theorem disk_ae {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ᵐ x ∂volume, disk p r y z x =
      (1-z)⁻¹ * p x * Complex.exp (-((r:ℂ)*z/(1-z))*(↑‖x-y‖:ℂ)^2) := by
  have hm := mem_tilt h hr (direction.decay_pos hr hz) (direction.B z)
    (line r direction.u direction.v)
  filter_upwards [Lp.coeFn_smul (direction.C z)
    (probe p y (line r direction.u direction.v) (direction.A r z) (direction.B z)),
    probe_ae hm] with x hx he
  change (direction.C z • probe p y (line r direction.u direction.v)
    (direction.A r z) (direction.B z)) x = _
  rw [hx,Pi.smul_apply,smul_eq_mul,he,tilt,direction_C,direction_A,direction_line,
    _root_.zero_apply,mul_zero,add_zero]
  simp only [neg_mul,neg_div,mul_assoc]

def normalized (p : PlaneH) (r : ℝ) (y : Plane₂) (z : ℂ) : PlaneH :=
  (↑‖disk p r y z‖ : ℂ)⁻¹ • disk p r y z

theorem disk_ne_zero {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    disk p r y z ≠ 0 := by
  intro he
  have hn := disk_norm_sq h hr hz
  rw [he,norm_zero,zero_pow (by norm_num)] at hn
  have hd : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact (inv_pos.mpr hd).ne' hn.symm

theorem normalized_norm {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖normalized p r y z‖ = 1 := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr (disk_ne_zero h hr hz)

/-- The normalized physical generating function has the Cayley width. -/
theorem normalized_width {p : PlaneH} {a : ℂ} {y : Plane₂}
    (hp : Width a p) (h : centered p a.re y) {z : ℂ} (hz : ‖z‖ < 1) :
    Width (a + 2*(a.re:ℂ)*z/(1-z)) (normalized p a.re y z) := by
  have hn := normalized_norm h hp.2.1 hz
  unfold normalized disk Direction.K at hn ⊢
  rw [← mul_smul] at hn ⊢
  have hw := unit_probe_width hp h (direction.decay_pos hp.2.1 hz) hn
  convert hw using 1
  rw [direction_A]
  ring

/-- Every disk point gives a physical plane/line pair of exactly the same width. -/
theorem common_test_pair {p : PlaneH} {a : ℂ} {y : Plane₂}
    (hp : Width a p) (h : centered p a.re y) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ v : LineH, Width (a + 2*(a.re:ℂ)*z/(1-z))
      (normalized p a.re y z) ∧ Width (a + 2*(a.re:ℂ)*z/(1-z)) v ∧
      Gaussian (separatedInput (normalized p a.re y z) v) := by
  have hw := normalized_width hp h hz
  obtain ⟨v,hv⟩ := Line.exists_width hw.2.1
  exact ⟨v,hw,hv,hw.product hv⟩

/-- In real width coordinates, the physical disk realizes multiplication
by the scalar Cayley transform used in the common-width geometry. -/
theorem normalized_real_width {p : PlaneH} {a z : ℝ} {y : Plane₂}
    (hp : Width (a:ℂ) p) (h : centered p a y) (hz : |z| < 1) :
    Width ((a * ArcBounds.CommonWidth.width z : ℝ):ℂ)
      (normalized p a y (z:ℂ)) := by
  have hz' : ‖(z:ℂ)‖ < 1 := by simpa using hz
  have hw := normalized_width hp h hz'
  convert hw using 1
  simp only [ArcBounds.CommonWidth.width,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_re]
  have hd : (1:ℂ)-(z:ℂ) ≠ 0 := by
    intro he
    have hz1 : z=1 := by exact_mod_cast (sub_eq_zero.mp he).symm
    simp [hz1] at hz
  field_simp
  ring

/-- The exact planar prefactor in the manuscript's Gaussian overlap bound. -/
theorem normalized_eq_sqrt {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    normalized p r y z = (√(1-‖z‖^2):ℂ) • disk p r y z := by
  have hn := congrArg Real.sqrt (disk_norm_sq h hr hz)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_inv] at hn
  rw [normalized,hn,← Complex.ofReal_inv,inv_inv]

/-- The physical test overlap controls the real part of the generating function. -/
theorem overlap_real_lower (g : PlaneH) {p : PlaneH} {r : ℝ} {y : Plane₂}
    (h : centered p r y) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    √(1-‖z‖^2) * (⟪g,disk p r y z⟫_ℂ).re ≤
      ‖⟪g,normalized p r y z⟫_ℂ‖ := by
  rw [normalized_eq_sqrt h hr hz,inner_smul_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sqrt_nonneg _)

set_option maxHeartbeats 400000 in
/-- The scalar common-width identity now acts on an actual Gaussian vector. -/
theorem common_coordinate_width {p : PlaneH} {s z : ℝ} {y : Plane₂}
    (hs : 0≤s) (hs' : s<1) (hz : 0≤z) (hz' : z≤1)
    (hp : Width (ArcBounds.CommonWidth.width s:ℂ) p)
    (hy : centered p (ArcBounds.CommonWidth.width s) y) :
    Width (ArcBounds.CommonWidth.width (ArcBounds.CommonWidth.commonRadius s z):ℂ)
      (normalized p (ArcBounds.CommonWidth.width s) y
        (-(ArcBounds.CommonWidth.planeRadius s z):ℂ)) := by
  have hr := ArcBounds.CommonWidth.plane_range hs hs' hz hz'
  have ha : |-(ArcBounds.CommonWidth.planeRadius s z)| < 1 := by
    rw [abs_neg,abs_of_nonneg hr.1]
    exact hr.2
  have hw := normalized_real_width (a := ArcBounds.CommonWidth.width s)
    (z := -(ArcBounds.CommonWidth.planeRadius s z)) hp hy ha
  rw [(ArcBounds.CommonWidth.common_width_identity hs hs' hz hz').1] at hw
  simpa only [Complex.ofReal_neg] using hw

end RadialWitness
end Strichartz.Free.Stability.SixProbe
