module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import all Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real

import all Init.Data.Nat.Fold

@[expose] public section

/-!
# The lens Jacobian in dimension three
The real line is parametrized by the open half-period. No
regularity of the functions is required for the two integral identities.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Lens

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ
def window := Ioo (-(π / 2)) (π / 2)
theorem measured : MeasurableSet window := measurableSet_Ioo
def time (θ : ℝ) := tan θ / 2
def rate (θ : ℝ) := (1 / cos θ ^ 2) / 2

theorem image_time : time '' window = univ := by
  refine eq_univ_of_forall (fun x => ?_)
  exact ⟨arctan (2*x),arctan_mem_Ioo _,by simp [time]⟩

theorem inj_time : InjOn time window := by
  intro a ha b hb he
  apply injOn_tan ha hb
  unfold time at he
  linarith only [he]

theorem deriv_time (θ : ℝ) (h : θ ∈ window) :
    HasDerivWithinAt time (rate θ) window θ :=
  ((hasDerivAt_tan_of_mem_Ioo h).div_const 2).hasDerivWithinAt

theorem ae_time {P : ℝ → Prop}
    (h : ∀ᵐ θ ∂volume.restrict window, P (time θ)) : ∀ᵐ t ∂volume, P t := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured] at h
  have hd : DifferentiableOn ℝ time ({θ : ℝ | ¬ P (time θ)} ∩ window) := by
    intro θ hθ
    exact (deriv_time θ hθ.2).differentiableWithinAt.mono inter_subset_right
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  intro t ht
  obtain ⟨θ,hθ,rfl⟩ := (show t ∈ time '' window by rw [image_time]; trivial)
  exact ⟨θ,⟨ht,hθ⟩,rfl⟩

theorem rank : Module.finrank ℝ Space = 3 := by
  simp [Space,Plane,Module.finrank_prod]

theorem haar : Measure.IsAddHaarMeasure (volume : Measure Space) := by
  unfold Space Plane
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem dilate (f : Space → ℝ) {r : ℝ} (hr : r ≠ 0) :
    (∫ x, f (r • x)) = |(r^3)⁻¹| * ∫ x, f x := by
  letI := haar
  have hh : (∫ x, f (r • x)) = ∫ x, f x ∂Measure.map (fun x => r • x) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv f).symm
  rw [hh,Measure.map_addHaar_smul volume hr,rank,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

theorem dilate_finite {f : Space → ℝ} {r : ℝ} (hr : r ≠ 0) (hf : Integrable f) :
    Integrable (fun x => f (r • x)) := by
  letI := haar
  let e := ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv : Space ≃ᵐ Space)
  apply (integrable_map_equiv e f).mp
  change Integrable f (Measure.map (fun x => r • x) volume)
  rw [Measure.map_addHaar_smul volume hr,rank]
  exact hf.smul_measure ENNReal.ofReal_ne_top

def density (z : ℂ) := ‖z‖^(10/3:ℝ)
def slice (u : ℝ × Space → ℂ) (s : ℝ) := ∫ x, density (u (s,x))

theorem pow_scale {z w : ℂ} {r : ℝ} (hr : 0 < r) (he : ‖z‖ = r^(3/2:ℝ)*‖w‖) :
    density z = r^5*density w := by
  unfold density
  rw [he,Real.mul_rpow (by positivity) (norm_nonneg _),← Real.rpow_mul hr.le,
    show (3/2:ℝ)*(10/3:ℝ) = (5:ℕ) by norm_num, Real.rpow_natCast]

def Identity (u v : ℝ × Space → ℂ) : Prop :=
  ∀ᵐ θ ∂volume.restrict window, ∀ᵐ x ∂volume,
    ‖u (time θ,x)‖ = (cos θ)^(3/2:ℝ)*‖v (θ,cos θ • x)‖

variable {u v : ℝ × Space → ℂ}

theorem Identity.slice_eq (h : Identity u v) :
    ∀ᵐ θ ∂volume.restrict window,
      |rate θ| • slice u (time θ) = (1/2:ℝ) * slice v θ := by
  filter_upwards [h,ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ ht
  have hc := cos_pos_of_mem_Ioo ht
  have hh : slice u (time θ) = ∫ x : Space, cos θ^5*density (v (θ,cos θ • x)) := by
    apply integral_congr_ae
    filter_upwards [hθ] with x hx
    exact pow_scale hc hx
  rw [hh,integral_const_mul,dilate (fun x => density (v (θ,x))) hc.ne',
    abs_of_pos (by positivity : 0 < (cos θ^3)⁻¹),
    abs_of_pos (by unfold rate; positivity : 0 < rate θ), smul_eq_mul]
  unfold rate slice
  field_simp

theorem Identity.integral (h : Identity u v) :
    (∫ t, slice u t) = 1/2 * ∫ θ in window, slice v θ := by
  have he := integral_image_eq_integral_abs_deriv_smul measured deriv_time inj_time
    (slice u)
  rw [image_time,setIntegral_univ,integral_congr_ae h.slice_eq,integral_const_mul] at he
  exact he

theorem Identity.finite (h : Identity u v)
    (hu : AEStronglyMeasurable (fun z => density (u z)) volume)
    (hv : Integrable (fun z => density (v z)) ((volume.restrict window).prod volume)) :
    Integrable (fun z => density (u z)) := by
  rw [Measure.volume_eq_prod] at hu ⊢
  refine (integrable_prod_iff hu).mpr ⟨ae_time ?_,?_⟩
  · filter_upwards [h,ae_restrict_mem measured,hv.prod_right_ae] with θ hθ ht hi
    have hc := cos_pos_of_mem_Ioo ht
    have hh := dilate_finite hc.ne' hi
    apply (hh.const_mul (cos θ^5)).congr
    filter_upwards [hθ] with x hx
    exact (pow_scale hc hx).symm
  · have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measured deriv_time inj_time
      (slice u)
    rw [image_time,integrableOn_univ] at he
    have hh : Integrable (slice v) (volume.restrict window) := hv.integral_prod_left
    have hi : Integrable (slice u) := he.mpr ((hh.const_mul (1/2)).congr (h.slice_eq.mono fun _ e => e.symm))
    have hn (z : ℂ) : ‖density z‖ = density z :=
      Real.norm_of_nonneg (by unfold density; positivity)
    apply hi.congr
    filter_upwards [] with x
    unfold slice
    symm
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => hn (u (x,y))

end Strichartz.Lens
