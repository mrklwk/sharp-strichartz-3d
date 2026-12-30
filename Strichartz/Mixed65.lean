module

public import Strichartz.Short65
import all Strichartz.Short65
public import Strichartz.Core64
import all Strichartz.Core64

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Mixed65
open Strichartz.Short65

/-- Check each index using its numeral directly. -/
def allBelow (n : Nat) (p : Fin n → Prop) (d : ∀ i, Decidable (p i)) :
    ∀ k, k ≤ n → Decidable (∀ i : Fin n, i.val < k → p i)
  | 0, _ => isTrue fun i h => False.elim (Nat.not_lt_zero _ h)
  | k+1, h =>
    match d ⟨k,h⟩ with
    | .isFalse hn => isFalse fun v => hn (v ⟨k,h⟩ (Nat.lt_succ_self _))
    | .isTrue ht =>
      match allBelow n p d k (Nat.le_of_lt h) with
      | .isFalse hn => isFalse fun v => hn (fun i hi => v i (Nat.lt_succ_of_lt hi))
      | .isTrue hh => isTrue fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|hi'
        · exact hh i hi'
        · have he : i = ⟨k,h⟩ := Fin.ext hi'
          exact he.symm ▸ ht

def scan (n : Nat) (p : Fin n → Prop) (d : ∀ i, Decidable (p i)) :
    Decidable (∀ i, p i) :=
  match allBelow n p d n (Nat.le_refl n) with
  | .isTrue ht => isTrue fun i => ht i i.isLt
  | .isFalse hn => isFalse fun v => hn (fun i _ => v i)

@[implicit_reducible] def grid (m n : Nat) (p : Fin m × Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) :=
  match scan m (fun i => ∀ j, p (i,j))
      (fun i => scan n (fun j => p (i,j)) (fun _ => inferInstance)) with
  | .isFalse h => isFalse (fun all => h (fun i j => all (i,j)))
  | .isTrue h => isTrue (fun i => h i.1 i.2)

def getNat (u : List Nat) (i j : Nat) := dig (getw u i) j
def getWide (u : List Nat) (i j : Nat) :=
  Nat.mod (Nat.shiftRight (getw u i) (Nat.mul 224 j)) (2^224)
def getGrp (u : List Nat) (i j : Nat) :=
  Nat.mod (Nat.shiftRight (getw u i) (Nat.mul 8 j)) 256
def getInt (u : List Nat) (i j : Nat) : Int :=
  let z := getNat u i j
  bif Nat.beq (Nat.mod z 2) 0 then Int.ofNat (Nat.div z 2) else Int.negSucc (Nat.div z 2)

end Strichartz.Mixed65
