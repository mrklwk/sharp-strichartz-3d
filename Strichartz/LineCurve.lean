module

public import Strichartz.LineTangentTail
import all Strichartz.LineTangentTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The normalized planar variation of a line tensor square. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Real
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def planeDirection (p : LineH) : PlaneH :=
  let m := 1-d.miss p
  (↑√(1-m^2):ℂ)⁻¹ • (lineSquare (d.v o₁) - (m:ℂ) • lineSquare p)

def planeCurve (p : LineH) (z : ℝ) : PlaneH :=
  (↑√(1-z):ℂ) • lineSquare p + (↑√z:ℂ) • d.planeDirection p

theorem curve_ground (hp : d.BestLine a p) :
    ⟪lineSquare (d.v o₁),lineSquare p⟫_ℂ = ((1-d.miss p : ℝ):ℂ) := by
  rw [lineSquare,lineSquare,Cube.inner_pair,hp.2.1,miss,sub_sub_cancel,
    Complex.ofReal_pow,sq]

theorem direction_perp (hp : d.BestLine a p) :
    ⟪d.planeDirection p,lineSquare p⟫_ℂ = 0 := by
  simp only [planeDirection,inner_smul_left,inner_sub_left,d.curve_ground hp,
    inner_self_eq_norm_sq_to_K,lineSquare_norm,hp.1.1,RCLike.ofReal_one,one_pow,
    Complex.conj_ofReal,mul_one,sub_self,mul_zero]

theorem direction_pos (p : LineH) (hu : 0 < d.miss p) :
    0 < 1-(1-d.miss p)^2 := by
  have h : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; positivity
  nlinarith only [hu,mul_nonneg hu.le h]

theorem direction_unit (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    ‖d.planeDirection p‖ = 1 := by
  let m := 1-d.miss p
  have hm : 0 ≤ m := by unfold m; rw [miss,sub_sub_cancel]; positivity
  have hx : 0 < 1-m^2 := d.direction_pos p hu
  have hn : ‖lineSquare (d.v o₁) - (m:ℂ) • lineSquare p‖^2 = 1-m^2 := by
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,d.curve_ground hp,norm_smul,
      lineSquare_norm,lineSquare_norm,d.line.norm_eq_one o₁,hp.1.1,Complex.norm_real,
      Real.norm_of_nonneg hm]
    change _ - 2*((m:ℂ)*(m:ℂ)).re + _ = 1-m^2
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hh := congrArg Real.sqrt hn
  rw [Real.sqrt_sq (norm_nonneg _)] at hh
  change ‖(↑√(1-m^2):ℂ)⁻¹ • _‖ = 1
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),hh,
    inv_mul_cancel₀ (sqrt_pos.mpr hx).ne']

theorem curve_unit (hp : d.BestLine a p) (hu : 0 < d.miss p)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : ‖d.planeCurve p z‖ = 1 := by
  have he : ⟪lineSquare p,d.planeDirection p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (d.direction_perp hp)
  have h : ‖d.planeCurve p z‖^2 = 1 := by
    rw [planeCurve,norm_add_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,he,mul_zero,mul_zero,
      norm_smul,norm_smul,d.direction_unit hp hu,lineSquare_norm,hp.1.1,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg _),one_mul,mul_one,mul_one,
      Real.sq_sqrt (sub_nonneg.mpr hz'),Real.sq_sqrt hz]
    simp
  simpa only [sqrt_sq (norm_nonneg _),sqrt_one] using congrArg Real.sqrt h

theorem curve_at (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    d.planeCurve p (d.miss p*(2-d.miss p)) = lineSquare (d.v o₁) := by
  have hm : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; exact (sq_pos_of_pos (d.best_line_pos hp)).le
  have hs : (↑√(1-(1-d.miss p)^2):ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (d.direction_pos p hu)).ne'
  rw [show d.miss p*(2-d.miss p) = 1-(1-d.miss p)^2 by ring,planeCurve,sub_sub_cancel,
    sqrt_sq hm,planeDirection]
  rw [smul_smul,mul_inv_cancel₀ hs,one_smul,add_sub_cancel]


/-- Projection of the normalized remainder against either copy of the
ground state. The other factor is unrestricted. -/
theorem direction_slice (hp : d.BestLine a p) (q : LineH) :
    let C : ℂ := (d.lineHit p:ℂ) / ↑√(1-(1-d.miss p)^2)
    ⟪d.planeDirection p,Cube.separatedInput q p⟫_ℂ = C * ⟪d.lineRemainder p,q⟫_ℂ ∧
    ⟪d.planeDirection p,Cube.separatedInput p q⟫_ℂ = C * ⟪d.lineRemainder p,q⟫_ℂ := by
  simp only [planeDirection,lineRemainder,inner_smul_left,inner_sub_left,lineSquare,
    Cube.inner_pair,inner_self_eq_norm_sq_to_K,hp.1.1,RCLike.ofReal_one,one_pow,hp.2.1,
    map_inv₀,map_pow,Complex.conj_ofReal,miss,sub_sub_cancel,Complex.ofReal_pow]
  constructor <;> ring

/-- Exact squared mass on modes with precisely one active coordinate. -/
theorem direction_single_mass (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    ∃ c z : ℂ, ‖z‖ = 1 ∧ p = z • Line.Fock.Basis.shifted hp.1.2.1 c 0 ∧
      let e := Line.Fock.Basis.shifted hp.1.2.1 c
      HasSum (fun n : ℕ =>
        ‖⟪d.planeDirection p,Cube.separatedInput (e (n+3)) p⟫_ℂ‖^2 +
        ‖⟪d.planeDirection p,Cube.separatedInput p (e (n+3))⟫_ℂ‖^2)
        (2*(1-d.miss p)/(1+(1-d.miss p))) := by
  obtain ⟨c,z,hz,he,_,_,ht⟩ := d.line_tangent_tail hp
  refine ⟨c,z,hz,he,?_⟩
  let C : ℂ := (d.lineHit p:ℂ) / ↑√(1-(1-d.miss p)^2)
  have hc : ‖C‖^2 = (1-d.miss p)/(1-(1-d.miss p)^2) := by
    unfold C
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (d.best_line_pos hp).le,
      Real.norm_of_nonneg (sqrt_nonneg _),div_pow,Real.sq_sqrt (d.direction_pos p hu).le]
    simp only [miss,sub_sub_cancel]
  have hv : (2*‖C‖^2) * d.miss p = 2*(1-d.miss p)/(1+(1-d.miss p)) := by
    have hm : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; positivity
    have hx := d.direction_pos p hu
    rw [hc]
    field_simp
    ring
  rw [← hv]
  refine (ht.mul_left (2*‖C‖^2)).congr_fun fun n => ?_
  simp only [(d.direction_slice hp _).1,(d.direction_slice hp _).2,C,norm_mul,mul_pow]
  ring

end Strichartz.Free.Decomposition
