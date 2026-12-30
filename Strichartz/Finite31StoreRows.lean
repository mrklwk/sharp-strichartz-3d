module

public import Strichartz.Finite31FastDecode
import all Strichartz.Finite31FastDecode
public import Mathlib.Data.Nat.Digits.Lemmas
import all Mathlib.Data.Nat.Digits.Lemmas

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Squares.Finite31
open List
set_option maxHeartbeats 2000000

def signDigit (a : ℕ) : ℤ := if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)

inductive Rows where
  | empty
  | node (key : ℕ) (digits : List ℕ) (lt gt : Rows)

def Rows.pack : Rows → Store
  | .empty => .empty
  | .node key digits lt gt => .node key (Nat.ofDigits (2^48) digits) lt.pack gt.pack

def Rows.find : Rows → ℕ → List ℕ
  | .empty, _ => []
  | .node key digits lt gt, k => if k=key then digits else if k<key then lt.find k else gt.find k

def Rows.valid : Rows → Bool
  | .empty => true
  | .node _ digits lt gt => digits.all (fun d => decide (d<2^48)) && lt.valid && gt.valid

theorem Rows.pack_find (t : Rows) (k : ℕ) : t.pack.find k = Nat.ofDigits (2^48) (t.find k) := by
  induction t with
  | empty => rfl
  | node key digits lt gt ihl ihg =>
    simp only [Rows.pack,Store.find,Rows.find]
    split_ifs <;> simp_all

theorem Rows.find_bounds (t : Rows) (h : t.valid=true) (k : ℕ) :
    ∀ d ∈ t.find k, d<2^48 := by
  induction t with
  | empty => simp [Rows.find]
  | node key digits lt gt ihl ihg =>
    have hh := Bool.and_eq_true_iff.mp h
    have ha := Bool.and_eq_true_iff.mp hh.1
    simp only [Rows.find]
    split_ifs
    · exact fun d hd => of_decide_eq_true (List.all_eq_true.mp ha.1 d hd)
    · exact ihl ha.2
    · exact ihg hh.2

theorem digit_ofDigits (digits : List ℕ) (h : ∀ d∈digits,d<2^48) (j : ℕ) :
    digit (Nat.ofDigits (2^48) digits) j = signDigit (digits[j]?.getD 0) := by
  unfold digit
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by positivity) _ h,
    Nat.ofDigits_mod_eq_head!]
  have he : (digits.drop j).head! = digits[j]?.getD 0 := by
    rw [List.head!_eq_head?_getD,List.head?_eq_getElem?]
    simp
  rw [he]
  have hb : digits[j]?.getD 0 < 2^48 := by
    by_cases hj : j<digits.length
    · simp only [List.getElem?_eq_getElem hj,Option.getD_some]
      exact h _ (List.getElem_mem hj)
    · have hn : digits[j]? = none := List.getElem?_eq_none (by omega)
      simp only [hn,Option.getD_none]
      norm_num
  rw [Nat.mod_eq_of_lt hb]
  rfl

def Rows.matchPack : Rows → Store → Bool
  | .empty, .empty => true
  | .node key digits lt gt, .node k word left right =>
      decide (key=k) && decide (Nat.ofDigits (2^48) digits=word) &&
        lt.matchPack left && gt.matchPack right
  | _, _ => false

theorem Rows.matchPack_sound (t : Rows) (s : Store) (h : t.matchPack s=true) :
    t.pack=s := by
  induction t generalizing s with
  | empty =>
    cases s with
    | empty => rfl
    | node key word lt gt => simp [Rows.matchPack] at h
  | node key digits lt gt ihl ihg =>
    cases s with
    | empty => simp [Rows.matchPack] at h
    | node k word left right =>
      simp only [Rows.matchPack,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hk,hw⟩,hl⟩,hr⟩
      simp only [Rows.pack,hk,hw,ihl left hl,ihg right hr]

def Rows.decoded (t : Rows) (width mult : ℕ) : Data :=
  { size := 2*width
    mult := mult
    coeff := fun tag j => signDigit ((t.find (pos tag (decide (width≤j))))[j%width]?.getD 0) }

theorem Rows.decoded_eq (t : Rows) (h : t.valid=true) (width mult : ℕ) :
    t.decoded width mult = Squares.decoded t.pack width mult := by
  rw [←Finite31.decoded_eq]
  unfold Rows.decoded Finite31.decoded
  congr 1
  funext tag j
  rw [t.pack_find,digit_ofDigits _ (t.find_bounds h _) (j%width)]

end Strichartz.Free.Stability.Hermite.Squares.Finite31
