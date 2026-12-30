module

public import Strichartz.BernsteinOrder
import all Strichartz.BernsteinOrder
public import Strichartz.GaussianSchurArithmetic
import all Strichartz.GaussianSchurArithmetic
public import Strichartz.GaussianSchurPolynomials
import all Strichartz.GaussianSchurPolynomials
public import Strichartz.SchurWeight
import all Strichartz.SchurWeight

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Finset Real
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

theorem denominator_coefficient_meaning (i : ℕ) (v : ℝ) :
    schurDenominator (sample i) (lowerMass i) v =
      polynomial 512 (denominatorCoefficient i) v := by
  have hl : polynomial 512 (fun j => (j:ℝ)/512) v = v := by
    simpa only [Nat.cast_ofNat] using polynomial_linear (by norm_num : 1 ≤ 512) v
  unfold denominatorCoefficient
  rw [polynomial_sub,polynomial_add,polynomial_const,polynomial_const_mul,
    hl,← even_bernstein_identity]
  rfl

theorem numerator_coefficient_meaning (i : ℕ) (v : ℝ) :
    correction v-kappa*(sample i)^2*v-centerReal i =
      polynomial 512 (numeratorCoefficient i) v := by
  have hl : polynomial 512 (fun j => (j:ℝ)/512) v = v := by
    simpa only [Nat.cast_ofNat] using polynomial_linear (by norm_num : 1 ≤ 512) v
  unfold numeratorCoefficient
  rw [polynomial_sub,polynomial_sub,polynomial_const,polynomial_const_mul,
    hl,← correction_bernstein_identity]

end Strichartz.GaussianMoments.SchurTree
