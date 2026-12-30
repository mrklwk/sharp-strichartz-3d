module

public import Strichartz.GaussianPowerIntegral
import all Strichartz.GaussianPowerIntegral
public import Mathlib.Algebra.Polynomial.Eval.Degree
import all Mathlib.Algebra.Polynomial.Eval.Degree

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite exact formula for the integral of any polynomial against
a Gaussian. Integrability is proved before expanding the integral. -/
noncomputable section
open Real MeasureTheory Polynomial Finset
namespace Strichartz.GaussianMoments

theorem spatial_polynomial_integrable {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x * exp (-b*x^2)) := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply integrable_finsetSum
  intro n hn
  simpa only [mul_assoc] using (power_integrable hb n).const_mul (P.coeff n)

def polynomialMoment (b : ℝ) (P : ℝ[X]) : ℝ :=
  ∑ n ∈ range (P.natDegree+1), P.coeff n * powerMoment b n

theorem polynomial_integral {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    (∫ x : ℝ, P.eval x * exp (-b*x^2)) = polynomialMoment b P := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  rw [integral_finsetSum]
  · unfold polynomialMoment
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mul_assoc,integral_const_mul,power_integral hb]
  · intro n hn
    simpa only [mul_assoc] using (power_integrable hb n).const_mul (P.coeff n)

end Strichartz.GaussianMoments
