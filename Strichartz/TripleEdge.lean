module

public import Strichartz.TripleHigh
import all Strichartz.TripleHigh
public import Strichartz.TripleBlockPoly
import all Strichartz.TripleBlockPoly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Identities near a pure power for the explicit invariant basis.
Only the first five columns can contribute. -/
namespace Strichartz.TripleBlock
noncomputable section
open Finset

def edge (n k i j : ℕ) := (row n (n-(i+j)) i j k : ℂ)

private theorem edge_sum {n k : ℕ} (hn : 19 ≤ n) (hk : 2*k ≤ n)
    {i j : ℕ} (h : i+j ≤ 4) :
    edge n k i j = ∑ l ∈ range (k+1),
      if l ≤ i ∧ l ≤ j ∧ k+l ≤ i+j then
        (k.choose l : ℂ) * ((n-2*k).choose (i+j-(k+l)) : ℂ) * ((i+j-2*l).choose (i-l) : ℂ)
      else 0 := by
  rw [edge,row_eq,Int.cast_sum]
  apply sum_congr rfl
  intro l hl
  simp only [mem_range] at hl
  by_cases he : l ≤ i ∧ l ≤ j
  · rw [if_pos (by omega : k-l ≤ n-(i+j) ∧ l ≤ i ∧ l ≤ j)]
    by_cases hh : k+l ≤ i+j
    · rw [if_pos (by omega : l ≤ i ∧ l ≤ j ∧ k+l ≤ i+j),
        Nat.choose_symm_of_eq_add (by omega : n-2*k = (n-(i+j)-(k-l))+(i+j-(k+l)))]
      push_cast
      rfl
    rw [if_neg (by omega : ¬ (l ≤ i ∧ l ≤ j ∧ k+l ≤ i+j)),
      Nat.choose_eq_zero_of_lt (by omega : n-2*k < n-(i+j)-(k-l))]
    simp
  rw [if_neg (by omega : ¬ (k-l ≤ n-(i+j) ∧ l ≤ i ∧ l ≤ j)),
    if_neg (by omega : ¬ (l ≤ i ∧ l ≤ j ∧ k+l ≤ i+j))]
  simp

private theorem next {n k : ℕ} (h : k ≤ n) :
    ((n.choose (k+1)):ℂ) = (n.choose k:ℂ)*(n-k:ℂ)/(k+1:ℂ) := by
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k : (k:ℂ)+1 ≠ 0)).mpr
  have hh := congrArg (fun x : ℕ => (x:ℂ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub h] at hh
  exact hh

def relations (n : ℕ) (f : ℕ → ℕ → ℂ) :=
  (n:ℂ)*f 0 0 = f 1 0+2*f 2 0-f 1 1 ∧
  3*f 3 0 = ((n:ℂ)-1)*f 1 0+f 2 1-f 1 1 ∧
  2*f 2 2-3*f 3 1 = ((n:ℂ)-2)*(f 2 0-f 1 1)-3*f 3 0+2*f 2 1


set_option maxHeartbeats 8000000 in
theorem edge_relations {n k : ℕ} (hn : 19 ≤ n) (hk : 2*k ≤ n) : relations n (edge n k) := by
  have h {i j : ℕ} (hh : i+j ≤ 4) := edge_sum hn hk hh
  unfold relations
  simp only [h (by decide : 0+0 ≤ 4),
    h (by decide : 1+0 ≤ 4),
    h (by decide : 2+0 ≤ 4),
    h (by decide : 1+1 ≤ 4),
    h (by decide : 3+0 ≤ 4),
    h (by decide : 2+1 ≤ 4),
    h (by decide : 2+2 ≤ 4),
    h (by decide : 3+1 ≤ 4)]
  by_cases hl : k ≤ 4
  · have h₁ := next (n:= n-2*k) (k:=0) (by omega)
    have h₂ := next (n:= n-2*k) (k:=1) (by omega)
    have h₃ := next (n:= n-2*k) (k:=2) (by omega)
    have h₄ := next (n:= n-2*k) (k:=3) (by omega)
    norm_num [Nat.cast_sub hk] at h₁ h₂ h₃ h₄
    norm_num [h₃,h₂,h₁,Nat.cast_sub hk] at h₄
    norm_num [h₂,h₁,Nat.cast_sub hk] at h₃
    interval_cases k <;> norm_num at h₂ h₃ h₄ <;> norm_num [sum_range_succ,h₄,h₃,h₂,h₁,Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_sub (by omega : 6 ≤ n),Nat.cast_sub (by omega : 8 ≤ n),show Nat.choose 4 2 = 6 by decide,show Nat.choose 3 2 = 3 by decide] <;>
      (try constructor) <;> (try constructor) <;> ring
  have he (i j : ℕ) (hij : i+j ≤ 4) (l : ℕ) : ¬(l ≤ i ∧ l ≤ j ∧ k+l ≤ i+j) := by omega
  simp only [if_neg (he _ _ (by decide : 0+0 ≤ 4) _),
    if_neg (he _ _ (by decide : 1+0 ≤ 4) _),
    if_neg (he _ _ (by decide : 2+0 ≤ 4) _),
    if_neg (he _ _ (by decide : 1+1 ≤ 4) _),
    if_neg (he _ _ (by decide : 3+0 ≤ 4) _),
    if_neg (he _ _ (by decide : 2+1 ≤ 4) _),
    if_neg (he _ _ (by decide : 2+2 ≤ 4) _),
    if_neg (he _ _ (by decide : 3+1 ≤ 4) _)]
  simp
