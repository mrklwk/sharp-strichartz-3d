module

public import Strichartz.TripleSumJoin
import all Strichartz.TripleSumJoin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Unnormalized line coefficients, their two tail moments, and the
squared defect from an arbitrary homogeneous invariant approximant. -/
open Finset
namespace Strichartz.TripleBlock
noncomputable section

def tailU (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range N, ((i+1).factorial:ℝ) * ‖f (i+1)‖^2

def tailZ (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range N, (2/5 - (x (i+1):ℝ)) * (((i+1).factorial:ℝ) * ‖f (i+1)‖^2)

def defect (f : ℕ → ℂ) (p : ∀ n, Col n → ℂ) (n : ℕ) : ℝ :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
    let c := n-a-b
    ↑(a.factorial * b.factorial * c.factorial) *
      ‖f a * f b * f c - entry (poly n (p n)) a b c‖^2

theorem defect_nonneg (f : ℕ → ℂ) (p : ∀ n, Col n → ℂ) (n : ℕ) : 0 ≤ defect f p n := by
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  dsimp only
  positivity

theorem x_bounds (i : ℕ) : (2:ℝ)/9 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ 2/5 := by
  by_cases hi : 10 ≤ i
  · rw [x_high hi]; norm_num
  have h : i ≤ 9 := by omega
  interval_cases i <;> norm_num [x]

theorem tailZ_le (N : ℕ) (f : ℕ → ℂ) : tailZ N f ≤ (2/5-2/9)*tailU N f := by
  rw [tailU,mul_sum]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (x_bounds (i+1)).1 _) (by positivity)

theorem tailZ_nonneg (N : ℕ) (f : ℕ → ℂ) : 0 ≤ tailZ N f :=
  sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (x_bounds (i+1)).2) (by positivity)

end
end Strichartz.TripleBlock
