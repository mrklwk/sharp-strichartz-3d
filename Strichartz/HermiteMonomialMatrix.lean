module

public import Strichartz.HermiteGaussianValues
import all Strichartz.HermiteGaussianValues
public import Strichartz.HermitePolynomialMultiplier
import all Strichartz.HermitePolynomialMultiplier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian diagonal entries of polynomial monomials in the moving
Gaussian coordinate. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem polynomial_monomial_matrix (c : ℝ) (k m n : ℕ) :
    polynomialMatrix (C c*X^k) m n = (c:ℂ)*matrixEntry (2*(k:ℝ)/3) m n := by
  unfold polynomialMatrix matrixEntry
  simp only [eval_mul,eval_C,eval_pow,eval_X,coordinate_power,Complex.ofReal_mul]
  simp only [mul_assoc]
  exact integral_const_mul (c:ℂ) _

theorem polynomial_monomial_diagonal (c : ℝ) (k n : ℕ) :
    (polynomialMatrix (C c*X^k) n n).re = c*gaussianDiagonal (1+2*(k:ℝ)/3) n := by
  rw [polynomial_monomial_matrix,gaussian_diagonal_matrix
    (by have := Nat.cast_nonneg (α:=ℝ) k; linarith : -1 < 2*(k:ℝ)/3)]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]

end Strichartz.Free.Gauss.Line.Fock.Basis
