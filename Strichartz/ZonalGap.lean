module

public import Strichartz.ZonalGlobal
import all Strichartz.ZonalGlobal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A uniform strict improvement to the cubic estimate off the constant mode.
The radial majorant suffices starting at degree six. The lower degrees
are checked by exact rational arithmetic. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.Zonal
open Tensor PolynomialTest

private theorem seventh : Cost.Radial.J 7 = 81591/262144 := by
  have h0 := Cost.Radial.step 0
  have h1 := Cost.Radial.step 1
  have h2 := Cost.Radial.step 2
  have h3 := Cost.Radial.step 3
  have h4 := Cost.Radial.step 4
  have h5 := Cost.Radial.step 5
  norm_num [Cost.Radial.J_zero,Cost.Radial.J_one] at *
  linarith

set_option maxHeartbeats 1600000 in
theorem positive_rate (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : n ≤ d/2) :
    rateSum d n ≤ 97/100 := by
  rcases lt_or_ge d 6 with h|h
  · have hn' : n ≤ 2 := by omega
    interval_cases d <;> interval_cases n <;> norm_num [rateSum,rate,amp,piece,scaleIn,
      sum_range_succ,sum_Ico_eq_sum_range,beta,eig,Nat.factorial,Nat.choose] at *
  · refine (rates d n hn).trans ?_
    apply (sq_le_sq₀ (upper_nn _) (by norm_num)).mp
    rw [upper_square]
    refine (Cost.Radial.square_decrease (show 3 ≤ d/2 by omega)).trans ?_
    norm_num [Cost.Radial.square,Cost.Radial.bound,Cost.Radial.weight,seventh]

variable (S : Finset R3) (z : R3 → ℂ)

theorem positive_row (d : ℕ) (hd : 0 < d) :
    rowValue S z d ^ 2 ≤ 97/100 * degreeMass S z d * convolution S z d :=
  row_bound S z d _ (by norm_num) (positive_rate d hd)

theorem cubic_gap_of_le (N : ℕ) (c : ℝ) (hc : 97/100 ≤ c) :
    (PolynomialTest.cubic S z N)^2 ≤
      (c * PolynomialTest.mass S z N + (1-c) * PolynomialTest.mass S z 0) *
        (PolynomialTest.mass S z N)^2 := by
  let b : ℕ → ℝ := fun i => c * degreeMass S z i +
    (if i = 0 then (1-c) * degreeMass S z 0 else 0)
  have hb (i : ℕ) : 0 ≤ b i := by
    by_cases hi : i = 0
    · subst i
      have h : b 0 = degreeMass S z 0 := by simp only [b,if_true]; ring
      rw [h]
      exact degreeMass_nonneg _ _ _
    · simp only [b,if_neg hi,add_zero]
      exact mul_nonneg (by linarith) (degreeMass_nonneg _ _ _)
  have hr (i : ℕ) : rowValue S z i ^ 2 ≤ b i * convolution S z i := by
    by_cases hi : i = 0
    · subst i
      have h : b 0 = degreeMass S z 0 := by simp only [b,if_true]; ring
      rw [h]
      exact all_rows _ _ _
    · simp only [b,if_neg hi,add_zero]
      exact (positive_row S z i (Nat.pos_of_ne_zero hi)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (degreeMass_nonneg _ _ _)) (convolution_nn _ _ _))
  have he : ∑ i ∈ range (N+1), b i =
      c * PolynomialTest.mass S z N + (1-c) * PolynomialTest.mass S z 0 := by
    change _ = c * (∑ i ∈ range (N+1), degreeMass S z i) +
      (1-c) * (∑ i ∈ range (0+1), degreeMass S z i)
    simp [b,sum_add_distrib,← mul_sum]
  have h := cs (range (N+1)) (rowValue S z) b (convolution S z)
      hb (convolution_nn _ _) (fun i _ => hr i)
  rw [← he]
  exact h.trans (mul_le_mul_of_nonneg_left (convolution_bound S z N)
    (sum_nonneg fun i _ => hb i))

theorem cubic_gap_strong (N : ℕ) :
    (PolynomialTest.cubic S z N)^2 ≤
      (97/100 * PolynomialTest.mass S z N + 3/100 * PolynomialTest.mass S z 0) *
        (PolynomialTest.mass S z N)^2 := by
  rw [show (3/100:ℝ) = 1 - 97/100 by norm_num]
  exact cubic_gap_of_le S z N _ le_rfl

theorem cubic_gap (N : ℕ) :
    (PolynomialTest.cubic S z N)^2 ≤
      (249/250 * PolynomialTest.mass S z N + 1/250 * PolynomialTest.mass S z 0) *
        (PolynomialTest.mass S z N)^2 := by
  rw [show (1/250:ℝ) = 1 - 249/250 by norm_num]
  exact cubic_gap_of_le S z N _ (by norm_num)

end Strichartz.Free.Gauss.Zonal
