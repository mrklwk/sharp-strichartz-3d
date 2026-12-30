module

public import Strichartz.Short65
import all Strichartz.Short65
public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/- Integer data shared by the two row-zero tests. -/
namespace Strichartz.Short65
open Finset Med Med.Finite30 Med.Finite31 Free.Stability.Hermite
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false

def lo (u : ℕ) := u % 4722366482869645213696
def hi (u : ℕ) := u >>> 72

def okPair (x : Entry) (z : ℕ) : Bool :=
  decide ((lo z : ℤ) = (Med.line (row 0).l (row 0).lo).1 * x.1 - x.2 ∧
    (hi z : ℤ) = (Med.line (row 0).l (row 0).hi).1 * x.1 - x.2)

theorem inputCheck :
    (List.range 104).all (fun i => (List.range (104-i)).all (fun j =>
      okPair ((row 0).read (i,j)) (raw i j))) = true := by decide +kernel

theorem inputEq (i j : ℕ) :
    (lo (raw i j) : ℤ) = (Med.line (row 0).l (row 0).lo).1 * ((row 0).read (i,j)).1 -
      ((row 0).read (i,j)).2 ∧
    (hi (raw i j) : ℤ) = (Med.line (row 0).l (row 0).hi).1 * ((row 0).read (i,j)).1 -
      ((row 0).read (i,j)).2 := by
  suffices h : okPair ((row 0).read (i,j)) (raw i j) = true from of_decide_eq_true h
  by_cases h : i+j < 104
  · exact List.all_eq_true.mp (List.all_eq_true.mp inputCheck i
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega))
  · have eq : (row 0).read (i,j) = ((row 0).c,(row 0).diag) := by
      have hc : (row 0).cutoff = 104 := rfl
      simp only [Row.read,hc,if_neg (show ¬ i+j < 8 by omega),if_neg h]
    have rr : raw i j = 1368564521414904861035524526962961134138000 := by
      unfold raw
      rw [Bool.cond_eq_ite,if_neg]
      rw [Nat.ble_eq]
      exact (show ¬ i+j ≤ 103 by omega)
    rw [eq,rr]
    decide +kernel

theorem amt_min (x y : ℕ) :
    amt x y = min (lo x + lo y + 607499147107210705537)
      (hi x + hi y + 591242462474696933546) := by
  exact Nat.sub_sub_eq_min _ _

theorem amt_cast (i j k t : ℕ) :
    (amt (raw i j) (raw k t) : ℤ) =
    wInt (row 0).diag (Med.line (row 0).l (row 0).lo) (Med.line (row 0).l (row 0).hi)
      ((row 0).read (i,j)) ((row 0).read (k,t)) := by
  have h₁ : (607499147107210705537:ℤ) =
      (Med.line (row 0).l (row 0).lo).2 + (row 0).diag := by decide +kernel
  have h₂ : (591242462474696933546:ℤ) =
      (Med.line (row 0).l (row 0).hi).2 + (row 0).diag := by decide +kernel
  rw [amt_min, Nat.cast_min]
  simp only [Nat.cast_add, (inputEq i j).1,(inputEq i j).2,(inputEq k t).1,(inputEq k t).2,
    Nat.cast_ofNat,h₁,h₂,wInt,Med.val]
  rw [← min_sub_sub_right, ← min_sub_sub_right, ← min_add_add_right]
  congr 1 <;> ring

theorem wt_eq (a b i j : ℕ) : wt a b i j =
    if valid i j ∧ valid (a-i) (b-j) then amt (raw i j) (raw (a-i) (b-j)) else 0 := by
  have h (x y : ℕ) : ok x y = true ↔ valid x y := by
    simp [ok,Nat.ble_eq, valid]
  simp only [wt,Bool.cond_eq_ite,Bool.and_eq_true,h]
  rfl

theorem wt_good (a b i j : ℕ) (h : valid i j ∧ valid (a-i) (b-j)) :
    0 < wt a b i j ∧ (wt a b i j : ℤ) = fastCost (row 0) a b i j := by
  have ne : ¬ (i=0 ∧ j=0 ∨ i=a ∧ j=b) := by
    simp only [valid,le_max_iff] at h
    omega
  rw [wt_eq, if_pos h]
  constructor
  · rw [amt_min]
    exact lt_min (by omega) (by omega)
  · simp only [fastCost, if_neg ne, if_pos h, fastRead_eq]
    exact amt_cast _ _ _ _

theorem sn_eq (n : ℕ) (f : ℕ → ℕ) : sn n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sn]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem sn_le (m n : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) (hi : i < m) (hj : j < n) :
    f i j ≤ sn m (fun k => sn n (f k)) := by
  simp only [sn_eq]
  exact le_trans (single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    (single_le_sum (f := fun k => ∑ l ∈ range n, f k l) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi))

def binCheck (n v : ℕ) : Bool :=
  decide (dig v 0 = 1) && (List.range n).all (fun i =>
   decide (dig v (i+1) * (i+1) = dig v i * (n-i)))

theorem digits (n v : ℕ) (h : binCheck n v = true) (k : ℕ) (hk : k ≤ n) :
    dig v k = n.choose k := by
  simp only [binCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact choose_unique n (dig v) h.1 h.2 k hk

#print axioms wt_good
end Strichartz.Short65
