module

public import Strichartz.EvenMultiplierPolynomial
import all Strichartz.EvenMultiplierPolynomial
public import Strichartz.HermiteDiagonalOrder
import all Strichartz.HermiteDiagonalOrder

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact monomial expansion of the original even multiplier. -/
noncomputable section
open Polynomial
namespace Strichartz.Schmidt.Replace
open Free.Gauss.Line.Fock.Basis

def evenPolynomial : ℝ[X] :=
    C (1/400)*X^0 +
    C (1647/50000)*X^1 +
    C (118089/12500)*X^2 +
    C (-637329/5000)*X^3 +
    C (43029063/50000)*X^4 +
    C (-154063287/50000)*X^5 +
    C (618219/100)*X^6 +
    C (-173489139/25000)*X^7 +
    C (405970389/100000)*X^8 +
    C (-19250973/20000)*X^9

theorem even_polynomial_eval (v : ℝ) : evenPolynomial.eval v = evenMultiplier v := by
  simp only [evenPolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold evenMultiplier
  ring

theorem even_diagonal_formula (n : ℕ) :
    (polynomialMatrix evenPolynomial n n).re =
      (1/400)*gaussianDiagonal 1 n +
      (1647/50000)*gaussianDiagonal (5/3) n +
      (118089/12500)*gaussianDiagonal (7/3) n +
      (-637329/5000)*gaussianDiagonal 3 n +
      (43029063/50000)*gaussianDiagonal (11/3) n +
      (-154063287/50000)*gaussianDiagonal (13/3) n +
      (618219/100)*gaussianDiagonal 5 n +
      (-173489139/25000)*gaussianDiagonal (17/3) n +
      (405970389/100000)*gaussianDiagonal (19/3) n +
      (-19250973/20000)*gaussianDiagonal 7 n := by
  simp only [evenPolynomial,polynomial_diagonal_add,polynomial_monomial_diagonal]
  norm_num

end Strichartz.Schmidt.Replace
