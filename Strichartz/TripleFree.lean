module

public import Strichartz.TripleLimit
import all Strichartz.TripleLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact complement norm of the free sixth moment. -/
noncomputable section
open MeasureTheory Real
open scoped Classical
namespace Strichartz.Free.Decomposition
open Lens ProductL2 Collision
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

private theorem beyond {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

theorem free_defect :
    let v := d.v o₁
    d.gap₆ = ‖three v v v - threeProj (generators ℝ) v v v‖^2 := by
  let p := d.v (.inl ())
  let q := p
  have hm : Measurable (sixthField p p q) := by
    rw [← tripleOsc_sq]
    exact (measurable_tripleOsc p p q).norm.pow_const (2:ℕ)
  obtain ⟨hi,hproj⟩ := line_projection p p q
  let u := fun z => (2*√3)*‖lineRep p z‖^4 * ‖lineRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((lineRep_measurable p).norm.pow_const (4:ℕ))).mul
      ((lineRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ ℝ+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hc := cos_pos_of_mem_Ioo ht
    have hd : Module.finrank ℝ ℝ + 2 = 3 := by simp
    have hpow (a : ℝ) : a^4 = (a^2)^2 := pow_mul a 2 2
    simp only [u,hpow,sixthField,lineOsc,if_pos ht,lineFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd,← Real.sqrt_eq_rpow,inv_pow,Real.sq_sqrt hc.le]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p q (θ+π,x) = sixthField p p q (θ,-x) := by
    simp only [sixthField,lineOsc,if_neg (beyond ht),if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul,hproj] at he
  have hh := Submodule.norm_sq_eq_add_norm_sq_starProjection (three p p p)
    (Submodule.span ℂ ((fun v : LineH => three v v v) '' generators ℝ)).topologicalClosure
  rw [Submodule.starProjection_orthogonal_val] at hh
  have hn : ‖three p p p‖ = 1 := by
    simp only [three,norm_tensor,p,d.line.norm_eq_one,mul_one]
  rw [hn,one_pow] at hh
  change 1 = ‖threeProj (generators ℝ) p p p‖^2 +
    ‖three p p p - threeProj (generators ℝ) p p p‖^2 at hh
  change 1 - (∫ t, d.P₆ t) = _
  erw [integral_prod _ hiu] at he
  change (∫ t, d.P₆ t) = ‖threeProj (generators ℝ) p p p‖^2 at he
  rw [he]
  exact sub_eq_of_eq_add' hh

end Strichartz.Free.Decomposition
