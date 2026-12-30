module

public import Strichartz.MultiplierPhase
import all Strichartz.MultiplierPhase
public import Strichartz.MultiplierCoefficientForms
import all Strichartz.MultiplierCoefficientForms
public import Strichartz.MultiplierScalarReduction
import all Strichartz.MultiplierScalarReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The integrated multiplier in the exact variables of Gaussian replacement. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Decomposition
open Lens Gauss.Line.Fock Gauss.Line.Fock.Basis Strichartz.Schmidt.Replace
set_option maxHeartbeats 1800000

variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem normalized_plane_average (hp : d.BestLine a p) :
    d.mag p^2*d.planeAvg o₁=(d.headPlane+d.t^2*d.mixedPlane)/d.lineHit p^2 := by
  rw [d.schmidt_plane_split]
  unfold mag t
  have hh := (d.best_line_pos hp).ne'
  have hf := d.first_pos.ne'
  field_simp

theorem multiplier_replacement_gram (hp : d.BestLine a p) (hu : d.miss p<1)
    (c phase : ℂ) (hphase : ‖phase‖=1) (he : p=phase • unitPacket hp.1.2.1 c) :
    d.replaceCost p ≤ gramBound d.t (d.lineHit p) (d.miss p)
      (‖planeCoefficient p d.R‖^2)
      (‖planarProjectionMap (d.g o₁) (planeCoefficient p d.R)‖^2)
      (planarCrossMap (d.g o₁) (planeCoefficient p d.R)).re
      (1-d.headPlane) d.mixedPlane (d.mag p^2*d.schmidtMultiplier hp.1.2.1 c) := by
  let Z := gramBound d.t (d.lineHit p) (d.miss p)
      (‖planeCoefficient p d.R‖^2)
      (‖planarProjectionMap (d.g o₁) (planeCoefficient p d.R)‖^2)
      (planarCrossMap (d.g o₁) (planeCoefficient p d.R)).re
      (1-d.headPlane) d.mixedPlane (d.mag p^2*d.schmidtMultiplier hp.1.2.1 c)
  have h := d.schmidt_multiplier_phase hp.1.2.1 c hphase he (d.mag p:ℂ)
    ((Schmidt.Replace.a*d.mag p^2:ℝ):ℂ)
  dsimp only at h
  rw [d.replacement_coefficient hp hu,d.coefficient_norm,d.coefficient_projected_norm] at h
  have hg := d.coefficient_projected_norm p 1 (d.t/d.lineHit p)
  simp only [Complex.ofReal_one,one_smul,one_pow,one_mul] at hg
  rw [d.normalized_coefficient hp,hg] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [d.normalized_plane_average hp] at h
  have h' : Gauss.Signed.cost (d.replaced p)
      ((d.mag p:ℂ) • F-((Schmidt.Replace.a*d.mag p^2:ℝ):ℂ) • d.replaced p) ≤ constant*Z := by
    simpa only [Z,gramBound,ratio,sub_sub_cancel,replaced,mul_one] using h
  have hz : 0≤Z := by
    have hc : 0≤Gauss.Signed.cost (d.replaced p)
        ((d.mag p:ℂ) • F-((Schmidt.Replace.a*d.mag p^2:ℝ):ℂ) • d.replaced p) := by
      exact integral_nonneg fun t => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    nlinarith only [h',hc,constant_pos]
  rw [d.replace_cost_eq]
  apply (div_le_iff₀ Variational.law.value_pos).mpr
  exact h'.trans ((mul_le_mul_of_nonneg_right Variational.gaussian_le_value hz).trans_eq
    (mul_comm _ _))

end Strichartz.Free.Decomposition
