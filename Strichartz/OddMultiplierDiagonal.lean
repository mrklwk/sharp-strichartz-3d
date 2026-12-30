module

public import Strichartz.HermiteGaussianBounds
import all Strichartz.HermiteGaussianBounds
public import Strichartz.HermiteMonomialMatrix
import all Strichartz.HermiteMonomialMatrix
public import Strichartz.MultiplierCoefficient
import all Strichartz.MultiplierCoefficient

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The required odd-multiplier diagonal bounds in every Hermite degree.
The estimates are stronger than 271/1000 and 201/1000 and use the
uniform recurrence rather than a finite numerical table. -/
noncomputable section
open Real Polynomial
namespace Strichartz.Schmidt.Replace
open Free.Gauss.Line.Fock.Basis

def oddPolynomial : ℝ[X] := Polynomial.C (4*kappa^3/(27*E^2))*X^3

theorem odd_polynomial_eval (v : ℝ) : oddPolynomial.eval v = oddMultiplier v := by
  simp only [oddPolynomial,eval_mul,eval_C,eval_pow,eval_X,oddMultiplier]
  ring

theorem odd_coefficient_nonneg : 0 ≤ 4*kappa^3/(27*E^2) := by
  have hp := kappa_pos
  positivity

theorem odd_coefficient_bound : 4*kappa^3/(27*E^2) ≤ (111/100:ℝ) := by
  simpa only [oddMultiplier,one_pow,mul_one] using odd_cubic (v:=1) (by norm_num)

theorem odd_diagonal_formula (n : ℕ) :
    (polynomialMatrix oddPolynomial n n).re =
      (4*kappa^3/(27*E^2))*gaussianDiagonal 3 n := by
  rw [oddPolynomial,polynomial_monomial_diagonal]
  norm_num

theorem odd_diagonal_nonzero (n : ℕ) (hn : 1 ≤ n) :
    (polynomialMatrix oddPolynomial n n).re ≤ (111/500:ℝ) := by
  rw [odd_diagonal_formula]
  have h1 := mul_le_mul_of_nonneg_right odd_coefficient_bound (gaussian_diagonal_nonneg 3 n)
  have h2 := mul_le_mul_of_nonneg_left (gaussian_three_nonzero n hn) (by norm_num : (0:ℝ) ≤ 111/100)
  linarith

theorem odd_diagonal_high (n : ℕ) (hn : 3 ≤ n) :
    (polynomialMatrix oddPolynomial n n).re ≤ (259/1500:ℝ) := by
  rw [odd_diagonal_formula]
  have h1 := mul_le_mul_of_nonneg_right odd_coefficient_bound (gaussian_diagonal_nonneg 3 n)
  have h2 := mul_le_mul_of_nonneg_left (gaussian_three_high n hn) (by norm_num : (0:ℝ) ≤ 111/100)
  linarith

theorem odd_diagonal_required (n : ℕ) (hn : 1 ≤ n) :
    (polynomialMatrix oddPolynomial n n).re ≤ (271/1000:ℝ) := by
  linarith [odd_diagonal_nonzero n hn]

theorem odd_diagonal_high_required (n : ℕ) (hn : 3 ≤ n) :
    (polynomialMatrix oddPolynomial n n).re ≤ (201/1000:ℝ) := by
  linarith [odd_diagonal_high n hn]

end Strichartz.Schmidt.Replace
