module

public import Strichartz.StabilityTable
import all Strichartz.StabilityTable
public import Mathlib.Data.Nat.Choose.Central
import all Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Vandermonde
import all Mathlib.Data.Nat.Choose.Vandermonde

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Binomial bound for the two endpoint rows of a planar Hermite block. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite

theorem central (m : ℕ) :
    (3*(m:ℝ)+1) * (m.centralBinom:ℝ)^2 ≤ ((4:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp := congrArg (Nat.cast (R:=ℝ)) (Nat.succ_mul_centralBinom_succ m)
    push_cast at hp ⊢
    apply le_of_mul_le_mul_left _ (show 0 < ((m:ℝ)+1)^2 by positivity)
    rw [← mul_assoc,mul_right_comm _ _ ((Nat.centralBinom _ : ℝ)^2),← mul_pow,hp,pow_succ (4:ℝ) m]
    linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ 16*((m:ℝ)+1)^2 by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (m.centralBinom:ℝ))]

theorem peak (m b : ℕ) (hm : 972 ≤ m) :
    54*(Nat.choose (2*m) b:ℝ) ≤ (2:ℝ)^(2*m) := by
  have hc : (Nat.choose (2*m) b:ℝ) ≤ m.centralBinom := by
    exact_mod_cast Nat.choose_le_centralBinom b m
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 54)).trans ?_
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  apply le_trans _ (central m)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [show (972:ℝ) ≤ m by exact_mod_cast hm]

def p (n b : ℕ) := 2*(n.choose b:ℝ)/2^n

theorem p_nn (n b : ℕ) : 0 ≤ p n b := by unfold p; positivity

theorem p_small {n b : ℕ} (hn : 1944 ≤ n) : p n b ≤ 1/27 := by
  unfold p
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  let m := n/2
  have hm : 972 ≤ m := by unfold m; omega
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with h|h
  · rw [h]
    linarith only [peak m b hm]
  rw [h,pow_succ]
  rcases b with _|b
  · simp only [Nat.choose_zero_right,Nat.cast_one]
    have hh := peak m 0 hm
    rw [Nat.choose_zero_right,Nat.cast_one] at hh
    linarith only [hh]
  rw [Nat.choose_succ_succ,Nat.cast_add]
  linarith only [peak m b hm,peak m (b+1) hm]

end Strichartz.Free.Stability.Hermite
