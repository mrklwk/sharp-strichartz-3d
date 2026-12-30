module

public import Strichartz.HermiteMonomialMatrix
import all Strichartz.HermiteMonomialMatrix
public import Strichartz.HermiteMultiplierOperator
import all Strichartz.HermiteMultiplierOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Linearity and order for the actual polynomial multiplier diagonal. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem polynomial_diagonal_integral (P : ℝ[X]) (n : ℕ) :
    (polynomialMatrix P n n).re =
      ∫ x : ℝ, P.eval (coordinate x)*‖standard n x‖^2 := by
  rw [← polynomial_act_entry,polynomial_act_quadratic,Complex.ofReal_re]

theorem polynomial_diagonal_add (P Q : ℝ[X]) (n : ℕ) :
    (polynomialMatrix (P+Q) n n).re =
      (polynomialMatrix P n n).re+(polynomialMatrix Q n n).re := by
  simp only [polynomial_diagonal_integral,eval_add,add_mul]
  exact integral_add (polynomial_act_integrable P (standard n))
    (polynomial_act_integrable Q (standard n))

theorem polynomial_diagonal_mono (P Q : ℝ[X])
    (hPQ : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → P.eval v ≤ Q.eval v) (n : ℕ) :
    (polynomialMatrix P n n).re ≤ (polynomialMatrix Q n n).re := by
  rw [polynomial_diagonal_integral,polynomial_diagonal_integral]
  apply integral_mono (polynomial_act_integrable P (standard n))
    (polynomial_act_integrable Q (standard n))
  intro x
  exact mul_le_mul_of_nonneg_right
    (hPQ _ (coordinate_pos x).le (coordinate_le_one x)) (sq_nonneg _)

end Strichartz.Free.Gauss.Line.Fock.Basis
