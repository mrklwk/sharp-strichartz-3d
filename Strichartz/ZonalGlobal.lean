module

public import Strichartz.ZonalTail
import all Strichartz.ZonalTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Summation of the cubic bound, independent of the finite certificate. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor PolynomialTest

variable (S : Finset R3) (z : R3 → ℂ)

theorem convolution_nn (d : ℕ) : 0 ≤ convolution S z d :=
  sum_nonneg fun _ _ => mul_nonneg (degreeMass_nonneg _ _ _) (degreeMass_nonneg _ _ _)

theorem convolution_bound (N : ℕ) :
    (∑ d ∈ range (N+1), convolution S z d) ≤ (PolynomialTest.mass S z N)^2 := by
  change _ ≤ (∑ i ∈ range (N+1), degreeMass S z i)^2
  rw [sq,sum_mul_sum]
  unfold convolution
  rw [sum_comm' (t' := range (N+1)) (s' := fun i => Ico i (N+1))
    (by simp only [mem_range,mem_Ico]; intros; omega)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
    mul_nonneg (degreeMass_nonneg _ _ _) (degreeMass_nonneg _ _ _)

theorem all_rows (d : ℕ) :
    rowValue S z d ^ 2 ≤ degreeMass S z d * convolution S z d := by
  rcases lt_or_ge d 4 with hd|hd
  · rw [← one_mul (degreeMass S z d)]
    apply row_bound S z d _ zero_le_one
    intro n hn
    have hn' : n ≤ 1 := by omega
    interval_cases d <;> interval_cases n <;> norm_num [rateSum,rate,amp,piece,scaleIn,
      sum_range_succ,sum_Ico_eq_sum_range,beta,eig,Nat.factorial,Nat.choose] at *
  · exact ordinary_row S z d hd

theorem cubic_square (N : ℕ) :
    (PolynomialTest.cubic S z N)^2 ≤ (PolynomialTest.mass S z N)^3 := by
  have h := cs (range (N+1)) (rowValue S z) (degreeMass S z) (convolution S z)
    (degreeMass_nonneg _ _) (convolution_nn _ _) (fun i _ => all_rows S z i)
  rw [show (PolynomialTest.mass S z N)^3 =
    PolynomialTest.mass S z N * (PolynomialTest.mass S z N)^2 by ring]
  exact h.trans (mul_le_mul_of_nonneg_left (convolution_bound S z N)
    (sum_nonneg fun i _ => degreeMass_nonneg _ _ i))

theorem grouped_row (I : Finset ℕ) (hi : ∀ d ∈ I, 28 ≤ d) :
    (∑ d ∈ I, rowValue S z d)^2 ≤
      (47/50 * (∑ d ∈ I, degreeMass S z d)) * ∑ d ∈ I, convolution S z d := by
  rw [mul_sum _ _ (47/50:ℝ)]
  exact cs _ _ _ _ (fun d => mul_nonneg (by norm_num) (degreeMass_nonneg _ _ _))
    (convolution_nn _ _) (fun d hd => large_row S z d (hi d hd))

end Strichartz.Free.Gauss.Zonal
