module

public import Strichartz.SchurWeight
import all Strichartz.SchurWeight

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace Strichartz.Schmidt.Replace
open GaussianMoments

theorem schur_average_split {s X ell δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → δ ≤ schurDenominator s X v) :
    average (fun x => schurWeight s X ell (coordinate x)) =
      kappa*s^2*√(3/5:ℝ)+average (fun x =>
        (correction (coordinate x)-kappa*s^2*coordinate x-ell)^2/
          schurDenominator s X (coordinate x)) := by
  have hS := schur_density_integrable (ell:=ell) hδ hD
  have hL : Integrable (fun x => density x*(kappa*s^2*coordinate x)) := by
    convert (monomial_integrable 1).const_mul (kappa*s^2) using 1
    ext x
    simp only [pow_one]
    ring
  have hQ : Integrable (fun x => density x*
      ((correction (coordinate x)-kappa*s^2*coordinate x-ell)^2/
        schurDenominator s X (coordinate x))) := by
    convert hS.sub hL using 1
    ext x
    simp only [Pi.sub_apply,schurWeight]
    ring
  change (∫ x, density x*schurWeight s X ell (coordinate x)) = _
  simp only [schurWeight,mul_add]
  rw [integral_add hL hQ]
  have hl : (∫ x, density x*(kappa*s^2*coordinate x)) = kappa*s^2*√(3/5:ℝ) := by
    have he (x : ℝ) : density x*(kappa*s^2*coordinate x) =
        (kappa*s^2)*(density x*coordinate x^1) := by ring
    simp_rw [he]
    rw [integral_const_mul]
    change kappa*s^2*average (fun x => coordinate x^1) = _
    rw [monomial_average]
    norm_num
  rw [hl]
  rfl

end Strichartz.Schmidt.Replace
