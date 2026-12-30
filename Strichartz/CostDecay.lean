module

public import Strichartz.CostCos
import all Strichartz.CostCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Real
namespace Strichartz.Cost.Radial

theorem ratio (k : ℕ) (hk : 1 ≤ k) :
    (2*(k:ℝ)+3)*J (k+1) ≤ (2*(k:ℝ)+2)*J k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := step 0
    norm_num [J_zero,J_one] at h ⊢
    linarith
  | succ k _ ih =>
    push_cast
    have he : (2*(k:ℝ)+4)*J (k+2) ≤ (2*(k:ℝ)+3)*J (k+1) := by
      linarith only [ih,step k]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ)+4 by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(k:ℝ)+5 by positivity),J_nn (k+1)]

theorem two_step (k : ℕ) (hk : 1 ≤ k) :
    ((k:ℝ)+2)*J (k+2) ≤ ((k:ℝ)+1)*J k := by
  linarith only [ratio k hk,step k]

def weight : ℕ → ℝ
  | 0 => 1
  | n+1 => weight n * ((2*(n:ℝ)+3)/(2*(n:ℝ)+2))

theorem weight_nn (n : ℕ) : 0 ≤ weight n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight]; positivity

def bound (n : ℕ) := weight n * (4/3 * J (2*n+1))
def square (n : ℕ) := (25/24:ℝ)^3 * bound n ^ 2

theorem decrease : Antitone bound := by
  apply antitone_nat_of_succ_le
  intro n
  rw [bound,bound,weight,show 2*(n+1)+1=2*n+1+2 by omega]
  have h := two_step (2*n+1) (by omega)
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < 2*(n:ℝ)+2 by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (weight_nn n)]

theorem square_decrease : Antitone square := by
  intro m n h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (weight_nn _) (mul_nonneg (by norm_num) (J_nn _))) (decrease h) _) (by norm_num)

end Strichartz.Cost.Radial
