module

public import Strichartz.HermiteWeightedMatrix
import all Strichartz.HermiteWeightedMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact integration of any polynomial in exp(-2x²/3) between any two
actual Hermite modes. The statement is uniform in the polynomial and modes. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem coordinate_power (k : ℕ) (x : ℝ) :
    coordinate x^k = exp (-(2*(k:ℝ)/3)*x^2) := by
  rw [coordinate,← exp_natCast_mul]
  congr 1
  ring

def polynomialMatrix (P : ℝ[X]) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, (↑(P.eval (coordinate x)):ℂ)*conj (standard m x)*standard n x

theorem polynomial_product (P : ℝ[X]) (m n : ℕ) (x : ℝ) :
    (↑(P.eval (coordinate x)):ℂ)*conj (standard m x)*standard n x =
    ∑ k ∈ range (P.natDegree+1), (P.coeff k:ℂ)*
      ((exp (-(2*(k:ℝ)/3)*x^2):ℂ)*conj (standard m x)*standard n x) := by
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Complex.ofReal_pow,coordinate_power]
  push_cast
  ring

theorem polynomial_matrix_integrable (P : ℝ[X]) (m n : ℕ) :
    Integrable (fun x : ℝ => (↑(P.eval (coordinate x)):ℂ)*
      conj (standard m x)*standard n x) := by
  simp_rw [polynomial_product]
  apply integrable_finsetSum
  intro k hk
  exact (matrix_integrable (by have := Nat.cast_nonneg (α:=ℝ) k; linarith :
    -1 < 2*(k:ℝ)/3) m n).const_mul (P.coeff k:ℂ)

theorem polynomial_matrix_expansion (P : ℝ[X]) (m n : ℕ) :
    polynomialMatrix P m n = ∑ k ∈ range (P.natDegree+1),
      (P.coeff k:ℂ)*matrixEntry (2*(k:ℝ)/3) m n := by
  unfold polynomialMatrix
  simp_rw [polynomial_product]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    change (∫ x : ℝ, (P.coeff k:ℂ)*
      ((exp (-(2*(k:ℝ)/3)*x^2):ℂ)*conj (standard m x)*standard n x)) = _
    exact integral_const_mul _ _
  · intro k hk
    exact (matrix_integrable (by have := Nat.cast_nonneg (α:=ℝ) k; linarith :
      -1 < 2*(k:ℝ)/3) m n).const_mul (P.coeff k:ℂ)

theorem polynomial_matrix_formula (P : ℝ[X]) (m n : ℕ) :
    polynomialMatrix P m n =
      (∑ k ∈ range (P.natDegree+1), P.coeff k *
        (polynomialMoment (1+2*(k:ℝ)/3) (realHermite m*realHermite n) /
          (√π*√(m.factorial:ℝ)*√(n.factorial:ℝ))):ℝ) := by
  rw [polynomial_matrix_expansion]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [matrix_formula (by have := Nat.cast_nonneg (α:=ℝ) k; linarith : -1 < 2*(k:ℝ)/3)]
  push_cast
  rfl

end Strichartz.Free.Gauss.Line.Fock.Basis
