module

public import Strichartz.MultiplierSquare
import all Strichartz.MultiplierSquare
public import Strichartz.EvenMultiplierPolynomial
import all Strichartz.EvenMultiplierPolynomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Uniform positivity of the Schur denominator. The polynomial
bounds are proved independently in EvenMultiplierPolynomial. -/
noncomputable section
namespace Strichartz.Schmidt.Replace

/-- The Schur denominator stays positive for every nonnegative X.
This bound is independent of the subdivision used for its integral. -/
theorem denominator_positive {X v : ℝ} (hX : 0 ≤ X) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/100000 ≤ evenMultiplier v+E*X-kappa*X^(2/3:ℝ)*v := by
  linarith only [odd_majorant hX hv,odd_cubic hv,even_cubic hv hv']

end Strichartz.Schmidt.Replace
