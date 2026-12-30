module

public import Strichartz.GaussianSchurCoefficientMeaning
import all Strichartz.GaussianSchurCoefficientMeaning
public import Strichartz.GaussianSchurEndpointSound
import all Strichartz.GaussianSchurEndpointSound
public import Strichartz.CompactMultiplierReduction
import all Strichartz.CompactMultiplierReduction
public import Strichartz.SchurAverage
import all Strichartz.SchurAverage

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact certificate bounds the actual Gaussian Schur integral
at every endpoint, with a uniform strictly positive denominator. -/
noncomputable section
open MeasureTheory Real Finset
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

theorem sample_denominator_lower (i : ℕ) (hi : i ≤ 600)
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/(commonDenominator:ℝ) ≤ schurDenominator (sample i) (lowerMass i) v := by
  rw [denominator_coefficient_meaning]
  exact polynomial_lower (fun j hj => checked_denominator_lower (endpoint_term i j hi hj)) hv hv'

theorem sample_schur_bound (i : ℕ) (hi : i ≤ 600) :
    average (fun x => schurWeight (sample i) (lowerMass i) (centerReal i) (coordinate x)) ≤
      A*lowerMass i+B := by
  rw [schur_average_split (by norm_num [commonDenominator] : (0:ℝ)<1/commonDenominator)
    (sample_denominator_lower i hi)]
  have h := compact_quotient 512 (denominatorCoefficient i) (numeratorCoefficient i)
    (schurDenominator (sample i) (lowerMass i))
    (fun v => correction v-kappa*(sample i)^2*v-centerReal i)
    (kappa*√(3/5:ℝ)*(sample i)^2) (A*lowerMass i+B)
    (fun j hj => checked_denominator_pos (endpoint_term i j hi hj))
    (denominator_coefficient_meaning i) (numerator_coefficient_meaning i)
    (endpoint_finite_bound i hi)
  convert h using 1 <;> ring

end Strichartz.GaussianMoments.SchurTree
