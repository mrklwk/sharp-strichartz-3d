module

public import Strichartz.Finite31StoreRows
import all Strichartz.Finite31StoreRows
public import Strichartz.Finite31GuardedDots
import all Strichartz.Finite31GuardedDots

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Squares.Finite31
open Finset
set_option maxHeartbeats 2000000

def vectorDot : List ℕ → List ℕ → ℤ
  | x::xs, y::ys => signDigit x * signDigit y + vectorDot xs ys
  | _, _ => 0

theorem vectorDot_eq (n : ℕ) (xs ys : List ℕ) (hx : xs.length≤n) (hy : ys.length≤n) :
    vectorDot xs ys = ∑ i ∈ range n, signDigit (xs[i]?.getD 0) * signDigit (ys[i]?.getD 0) := by
  induction n generalizing xs ys with
  | zero =>
    have hxs : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hys : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs; subst ys
    simp [vectorDot]
  | succ n ih =>
    cases xs with
    | nil => simp [vectorDot,signDigit]
    | cons x xs =>
      cases ys with
      | nil => simp [vectorDot,signDigit]
      | cons y ys =>
        rw [Finset.sum_range_succ']
        simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,vectorDot]
        rw [ih xs ys (by simpa using hx) (by simpa using hy)]
        ring

def Rows.bounded (width : ℕ) : Rows → Bool
 | .empty => true
 | .node _ ds lt gt => decide (ds.length≤width) && lt.bounded width && gt.bounded width

theorem Rows.find_length (t : Rows) (width : ℕ) (h : t.bounded width=true) (k : ℕ) :
    (t.find k).length≤width := by
  induction t with
  | empty => simp [Rows.find]
  | node key ds lt gt ihl ihg =>
    simp only [Rows.bounded,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Rows.find]
    split_ifs
    · exact h.1.1
    · exact ihl h.1.2
    · exact ihg h.2

def Rows.rawDot (t : Rows) (p q : Tag) : ℤ :=
  vectorDot (t.find (pos p false)) (t.find (pos q false)) +
  vectorDot (t.find (pos p true)) (t.find (pos q true))

theorem Rows.rawDot_eq (t : Rows) (w m : ℕ) (hw : t.bounded w=true) (p q : Tag) :
    t.rawDot p q = ∑ i ∈ range (2*w),
      (t.decoded w m).coeff p i * (t.decoded w m).coeff q i := by
  rw [show 2*w=w+w by omega, Finset.sum_range_add]
  unfold Rows.rawDot
  rw [vectorDot_eq w _ _ (t.find_length w hw _) (t.find_length w hw _),
    vectorDot_eq w _ _ (t.find_length w hw _) (t.find_length w hw _)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hl : i<w := Finset.mem_range.mp hi
    have hn : ¬ (w ≤ i) := by omega
    simp [Rows.decoded,hn,Nat.mod_eq_of_lt hl]
  · apply Finset.sum_congr rfl
    intro i hi
    have hl : i<w := Finset.mem_range.mp hi
    have hn : w ≤ w+i := by omega
    simp [Rows.decoded,hn,Nat.add_mod,Nat.mod_eq_of_lt hl]

def Rows.correction (t : Rows) (w m a b : ℕ) (i k : Index) : ℚ :=
  if active (i,k) ∧ active (other a b k,other a b i) then
    if diff (some (i,k))=diff (some (other a b k,other a b i)) then
      ((m:ℚ)/10^21) * t.rawDot (some (i,k)) (some (other a b k,other a b i))
    else 0
  else 0

theorem Rows.correction_eq (t : Rows) (w m : ℕ) (hw : t.bounded w=true)
    (a b : ℕ) (i k : Index) :
    t.correction w m a b i k = (t.decoded w m).C a b i k := by
  rw [←Hermite.Finite31.guardedDotCorrection_eq]
  unfold Rows.correction Hermite.Finite31.guardedDotCorrection
  split_ifs
  · rw [Rows.rawDot_eq t w m hw]
    rfl
  · rfl
  · rfl

def Rows.matrix (t : Rows) (w m : ℕ) (r : Row) (a b : ℕ) :
    Gauss.RatTest.Mat (Representatives a b) :=
  Squares.kernel a b (fun i k => diag r a b i k - P a b i k - t.correction w m a b i k)

theorem Rows.matrix_eq (t : Rows) (w m : ℕ) (hw : t.bounded w=true)
    (r : Row) (a b : ℕ) :
    t.matrix w m r a b = (t.decoded w m).matrix r a b := by
  simp only [Rows.matrix,Rows.correction_eq _ _ _ hw,Data.matrix]

#print axioms Rows.matrix_eq
end Strichartz.Free.Stability.Hermite.Squares.Finite31
