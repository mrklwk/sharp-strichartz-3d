module

public import Strichartz.HermitePolynomialMultiplier
import all Strichartz.HermitePolynomialMultiplier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The finite multiplier matrices are the quadratic forms of the actual
Hermite expansions, including all mixed terms. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

def finiteExpansion (S : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ S, c n*standard n x

theorem finite_product (S : Finset ℕ) (c : ℕ → ℂ) (x : ℝ) (W : ℝ) :
    (W*‖finiteExpansion S c x‖^2:ℝ) =
      ∑ m ∈ S, ∑ n ∈ S, conj (c m)*c n*
        ((W:ℂ)*conj (standard m x)*standard n x) := by
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',finiteExpansion,map_sum]
  simp only [Finset.sum_mul,Finset.mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem finite_integrable (P : ℝ[X]) (S : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun x : ℝ => (P.eval (coordinate x)*‖finiteExpansion S c x‖^2:ℝ)) := by
  have hi : Integrable (fun x : ℝ =>
      (↑(P.eval (coordinate x)*‖finiteExpansion S c x‖^2):ℂ)) := by
    simp_rw [finite_product]
    apply integrable_finsetSum
    intro m hm
    apply integrable_finsetSum
    intro n hn
    exact (polynomial_matrix_integrable P m n).const_mul (conj (c m)*c n)
  exact hi.re.congr (Filter.Eventually.of_forall fun x => rfl)

theorem finite_quadratic_form (P : ℝ[X]) (S : Finset ℕ) (c : ℕ → ℂ) :
    (↑(∫ x : ℝ, P.eval (coordinate x)*‖finiteExpansion S c x‖^2):ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, conj (c m)*c n*polynomialMatrix P m n := by
  rw [← integral_complex_ofReal]
  simp_rw [finite_product]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      exact integral_const_mul _ _
    · intro n hn
      exact (polynomial_matrix_integrable P m n).const_mul (conj (c m)*c n)
  · intro m hm
    apply integrable_finsetSum
    intro n hn
    exact (polynomial_matrix_integrable P m n).const_mul (conj (c m)*c n)

theorem finite_matrix_nonneg (P : ℝ[X])
    (hP : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ P.eval v)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ (∑ m ∈ S, ∑ n ∈ S, conj (c m)*c n*polynomialMatrix P m n).re := by
  rw [← finite_quadratic_form,Complex.ofReal_re]
  apply integral_nonneg
  intro x
  exact mul_nonneg (hP _ (coordinate_pos x).le (coordinate_le_one x)) (sq_nonneg _)

end Strichartz.Free.Gauss.Line.Fock.Basis
