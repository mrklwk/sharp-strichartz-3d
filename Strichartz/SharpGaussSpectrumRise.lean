module

public import Strichartz.SharpGaussSpectrumLaguerre
import all Strichartz.SharpGaussSpectrumLaguerre

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite differences of the gamma moments -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Spectrum

def rise (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rise x k * (x+k)

theorem rise_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < rise x k := by
  induction k with
  | zero => simp [rise]
  | succ k ih => rw [rise]; positivity

theorem rise_add (x : ℝ) (j k : ℕ) : rise x (j+k) = rise x j * rise (x+j) k := by
  induction k with
  | zero => simp [rise]
  | succ k ih => rw [← Nat.add_assoc,rise,ih,rise,Nat.cast_add]; ring

theorem rise_bin (α : ℝ) (n : ℕ) :
    rise (α+1) n = bin (n+α) n * n.factorial := by
  induction n with
  | zero => simp [bin,rise]
  | succ n ih =>
    have he := bin_chain ((n:ℝ)+1+α) 1 n
    rw [show (n:ℝ)+1+α-↑(1:ℕ) = n+α by norm_num;ring,show 1+n = n+1 by omega,
      Nat.choose_one_right] at he
    rw [show bin ((n:ℝ)+1+α) 1 = (n:ℝ)+1+α by simp [bin]] at he
    rw [rise,ih,Nat.factorial_succ]
    push_cast at he ⊢
    linear_combination (n.factorial:ℝ)*he

theorem weight_split (α : ℝ) {i n : ℕ} (hi : i ≤ n) :
    bin (n+α) (n-i) * bin (i+α) i = bin (n+α) n * ↑(n.choose i) := by
  have h := bin_split α (n := n) (j := n-i) (k := 0) (by omega)
  rw [Nat.sub_sub_self hi,Nat.sub_zero,Nat.sub_zero,Nat.choose_symm hi] at h
  exact h

def diff (x : ℝ) (n k : ℕ) :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * ((-1:ℝ)^i * rise (x+i) k)

theorem diff_step (x : ℝ) (n k : ℕ) :
    diff x (n+1) (k+1) = -((k:ℝ)+1) * diff (x+1) n k := by
  unfold diff
  rw [Finset.sum_choose_succ_mul (fun i _ => (-1:ℝ)^i * rise (x+i) (k+1)) n,
    ← sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := rise_add (x+i) 1 k
  rw [show 1+k = k+1 by omega,show rise (x+i) 1 = x+i by simp [rise]] at h
  rw [h,rise,pow_succ,Nat.cast_add,Nat.cast_one,
    show x+(i+1:ℝ) = x+(i:ℝ)+1 by ring,show x+1+(i:ℝ) = x+(i:ℝ)+1 by ring]
  ring

theorem diff_lower (x : ℝ) {n k : ℕ} (h : k < n) : diff x n k = 0 := by
  induction k generalizing n x with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold diff
    rw [Finset.sum_choose_succ_mul (fun i _ => (-1:ℝ)^i * rise (x+i) 0) m,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    simp [rise,pow_succ]
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [diff_step,ih _ (by omega : k < m),mul_zero]

theorem diff_self (x : ℝ) (n : ℕ) : diff x n n = (-1)^n * n.factorial := by
  induction n generalizing x with
  | zero => simp [diff,rise]
  | succ n ih => rw [diff_step,ih,Nat.factorial_succ,pow_succ]; push_cast;ring

end Strichartz.Free.Gauss.Spectrum
