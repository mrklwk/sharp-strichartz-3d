module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
import all Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A kernel-checkable identity for finite sums
A list stores a key and a nonnegative integer multiplicity at each occurrence.
The order and the splitting of multiplicities are immaterial. Equality of
two packed integers proves equality of the sums against every real function
when the total multiplicity is smaller than one digit.
-/
namespace Strichartz.Cost
abbrev Bag := List (ℕ × ℕ)

def pack (b : ℕ) (s : Bag) := (s.map fun i => i.2*b^i.1).sum
def count (s : Bag) := (s.map Prod.snd).sum
def digit (s : Bag) := (s.map fun i => if i.1 = 0 then i.2 else 0).sum
def drop (s : Bag) := s.map fun i => (i.1-1, if i.1 = 0 then 0 else i.2)
noncomputable def read (p : ℕ → ℝ) (s : Bag) := (s.map fun i => (i.2:ℝ)*p i.1).sum

theorem pack_step (b : ℕ) (s : Bag) :
    pack b s = digit s + b*pack b (drop s) := by
  induction s with
  | nil => simp [pack,digit,drop]
  | cons i s ih =>
    obtain ⟨_|i,a⟩ := i <;>
      simp [pack,digit,drop,pow_succ] at ih ⊢ <;> rw [ih] <;> ring

theorem read_step (p : ℕ → ℝ) (s : Bag) :
    read p s = (digit s:ℝ)*p 0 + read (fun k => p (k+1)) (drop s) := by
  induction s with
  | nil => simp [read,digit,drop]
  | cons i s ih =>
    obtain ⟨_|i,a⟩ := i <;>
      simp [read,digit,drop] at ih ⊢ <;> rw [ih] <;> ring

theorem digit_count (s : Bag) : digit s + count (drop s) = count s := by
  induction s with
  | nil => simp [digit,drop,count]
  | cons i s ih =>
    obtain ⟨_|i,a⟩ := i <;> simp [digit,count,drop] at ih ⊢ <;> omega

theorem read_of_zero (b : ℕ) (hb : 1 < b) (p : ℕ → ℝ) (s : Bag)
    (he : pack b s = 0) : read p s = 0 := by
  induction s with
  | nil => simp [read]
  | cons i s ih =>
    obtain ⟨i,a⟩ := i
    have hh : a*b^i + pack b s = 0 := he
    have hp : 0 < b^i := Nat.pow_pos (by omega)
    have hz := (Nat.mul_eq_zero.mp (show a*b^i = 0 by omega)).resolve_right hp.ne'
    change (a:ℝ)*p i + read p s = _
    rw [ih (by omega),hz]
    simp

theorem read_eq {b : ℕ} (hb : 1 < b) (p : ℕ → ℝ) (s t : Bag)
    (hs : count s < b) (ht : count t < b) (h : pack b s = pack b t) :
    read p s = read p t := by
  generalize hn : pack b s = n
  have hn' : pack b t = n := h.symm.trans hn
  clear h
  induction n using Nat.strong_induction_on generalizing p s t with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz] at hn hn'
      rw [read_of_zero b hb p s hn,read_of_zero b hb p t hn']
    have he (l : Bag) (hc : count l < b) (hh : pack b l = n) :
        digit l = n % b ∧ pack b (drop l) = n / b := by
      rw [pack_step] at hh
      have hd := digit_count l
      rw [← hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show digit l < b by omega),
        Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt (show digit l < b by omega),
        zero_add]
      exact ⟨rfl,rfl⟩
    obtain ⟨he₁,hs'⟩ := he s hs hn
    obtain ⟨he₂,ht'⟩ := he t ht hn'
    rw [read_step p s,read_step p t,he₁,he₂]
    have h₁ := digit_count s
    have h₂ := digit_count t
    rw [ih (n/b) (Nat.div_lt_self (by omega) hb) _ (drop s) (drop t)
      (by omega) (by omega) hs' ht']

end Strichartz.Cost
