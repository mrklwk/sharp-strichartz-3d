module

public import Strichartz.Finite30Packed
import all Strichartz.Finite30Packed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A checked recurrence table for the packed Krawtchouk polynomials.
The powers are evaluated once at index zero; every following entry is
certified by one integer recurrence. No compiled evaluator is used. -/
namespace Strichartz.Med.Finite31
open Finite30
set_option maxHeartbeats 1000000

def wordOffset (n : ℕ) : ℤ :=
  let B : ℕ := 2^(n+2)
  (2^n:ℤ)*((B^(n+1)-1)/(B-1):ℕ)

theorem packedWord_step (n i : ℕ) (hi : i<n) :
    (1+(2^(n+2):ℕ):ℤ)*(packedWord n (i+1)-wordOffset n) =
      (1-(2^(n+2):ℕ):ℤ)*(packedWord n i-wordOffset n) := by
  have hn : n-i = (n-(i+1))+1 := by omega
  simp only [packedWord,wordOffset,add_sub_cancel_right]
  rw [hn,pow_succ,pow_succ]
  ring

theorem packedWord_unique (n : ℕ) (v : ℕ → ℤ)
    (h0 : v 0=packedWord n 0)
    (hs : ∀ i<n,
      (1+(2^(n+2):ℕ):ℤ)*(v (i+1)-wordOffset n) =
        (1-(2^(n+2):ℕ):ℤ)*(v i-wordOffset n)) :
    ∀ i≤n,v i=packedWord n i := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have hi' : i<n := by omega
    have hb : (1+(2^(n+2):ℕ):ℤ) ≠ 0 := by positivity
    have he := hs i hi'
    rw [ih (by omega)] at he
    have hh := he.trans (packedWord_step n i hi').symm
    have hv := mul_left_cancel₀ hb hh
    omega

def wordValue (v : List ℤ) (i : ℕ) : ℤ := v[i]?.getD 0

def wordTableCheck (n : ℕ) (v : List ℤ) : Bool :=
  decide (v.length=n+1) && decide (wordValue v 0=packedWord n 0) &&
    (List.range n).all (fun i => decide (
      (1+(2^(n+2):ℕ):ℤ)*(wordValue v (i+1)-wordOffset n) =
        (1-(2^(n+2):ℕ):ℤ)*(wordValue v i-wordOffset n)))

theorem wordTable_sound (n : ℕ) (v : List ℤ)
    (h : wordTableCheck n v=true) :
    ∀ i≤n,wordValue v i=packedWord n i := by
  simp only [wordTableCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  apply packedWord_unique
  · tauto
  · tauto

def tableK (n : ℕ) (v : List ℤ) (i r : ℕ) : ℤ :=
  if i≤n then
    if r≤n then
      (((wordValue v i).toNat / (2^(n+2))^r) % (2^(n+2)) : ℕ) - (2^n:ℤ)
    else 0
  else packedK n i r

theorem tableK_eq (n : ℕ) (v : List ℤ) (h : wordTableCheck n v=true)
    (i r : ℕ) : tableK n v i r=packedK n i r := by
  by_cases hi : i≤n
  · simp only [tableK,packedK,if_pos hi,wordTable_sound n v h i hi]
  · simp [tableK,hi]

end Strichartz.Med.Finite31
