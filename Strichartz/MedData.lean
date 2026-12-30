module

public import Strichartz.MedBin
import all Strichartz.MedBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The executable table is extracted from the rows in the formal
statement. Its lower weights use integer slopes and intercepts. -/
namespace Strichartz.Med
open Free.Stability.Hermite

def exportData (r : Row) : Data where
  L := r.cutoff
  c := r.c
  h := r.diag
  lam := r.l
  lo := r.lo
  hi := r.hi
  words := Array.ofFn fun i : Fin (r.cutoff*r.cutoff) =>
    r.read (i.val/r.cutoff,i.val%r.cutoff)

theorem export_read (r : Row) (hr : r.check = true) (i j : ℕ) :
    (exportData r).read i j = r.read (i,j) := by
  simp only [Data.read,exportData]
  split
  · next h =>
    have hj : j < r.cutoff := by omega
    have hi : i*r.cutoff+j < r.cutoff*r.cutoff :=
      lt_of_lt_of_le (by rw [Nat.succ_mul];omega : i*r.cutoff+j < (i+1)*r.cutoff)
        (Nat.mul_le_mul_right _ (by omega))
    rw [Array.getElem?_ofFn,dif_pos hi,Option.getD_some]
    have hc : 0 < r.cutoff := by omega
    dsimp only
    rw [Nat.mul_comm i r.cutoff,Nat.mul_add_div hc,Nat.div_eq_of_lt hj,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  · next h => exact (r.constant_from hr (i:=(i,j)) (by dsimp;omega)).symm

end Strichartz.Med
namespace Strichartz.Med
open Free.Stability.Hermite

theorem floor_le (q : ℚ) : (Rat.floor q:ℝ) ≤ (q:ℝ) := by
  have he : (Rat.floor q:ℚ) ≤ q := Int.floor_le q
  simpa only [Rat.cast_intCast] using (Rat.cast_le (K:=ℝ)).mpr he

theorem val_le (l v : ℚ) (x : ℕ) :
    (val (line l v) x:ℝ) ≤
      (1 + Free.Stability.weight l v ((x:ℝ)/10^6)) * mass := by
  unfold val line
  dsimp only
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_right (floor_le _) (Nat.cast_nonneg _))
    (floor_le _)).trans ?_
  simp only [mass,Free.Stability.weight,Free.Stability.intercept]
  push_cast
  exact le_of_eq (by ring)

theorem wInt_le (r : Row) (i j : Index) :
    (wInt r.diag (line r.l r.lo) (line r.l r.hi) (r.read i) (r.read j):ℝ) ≤
      (1+r.interior i j) * mass := by
  let t := (r.read i).1 + (r.read j).1
  have he : (t:ℝ)/10^6 = r.x i+r.x j := by unfold Row.x t; rw [Nat.cast_add,add_div]
  have hl := val_le r.l r.lo t
  have hh := val_le r.l r.hi t
  rw [he] at hl hh
  unfold wInt Row.interior Free.Stability.envelope
  rw [Int.cast_add,Int.cast_sub,Int.cast_sub,Int.cast_min]
  change min (val (line r.l r.lo) t:ℝ) (val (line r.l r.hi) t:ℝ) - _ - _ + _ ≤ _
  rcases le_total (Free.Stability.weight r.l r.lo (r.x i+r.x j))
      (Free.Stability.weight r.l r.hi (r.x i+r.x j)) with h|h
  · rw [min_eq_left h]
    have hs := (min_le_left (val (line r.l r.lo) t:ℝ) (val (line r.l r.hi) t:ℝ)).trans hl
    unfold Row.h mass at *
    push_cast at hs ⊢
    linarith only [hs]
  · rw [min_eq_right h]
    have hs := (min_le_right (val (line r.l r.lo) t:ℝ) (val (line r.l r.hi) t:ℝ)).trans hh
    unfold Row.h mass at *
    push_cast at hs ⊢
    linarith only [hs]

def fee (r : Row) (a b : ℕ) :=
  edge r.l (r.read (a,b)).1 (a+b) ((a+b).choose b)

theorem fee_le (r : Row) (a b : ℕ) : (fee r a b:ℝ) ≤ (1-r.z (a,b)) * mass := by
  rw [fee,edge]
  refine (floor_le _).trans_eq ?_
  unfold Row.z Row.x p mass
  dsimp only
  push_cast
  norm_num

end Strichartz.Med
