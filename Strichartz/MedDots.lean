module

public import Strichartz.MedCache
import all Strichartz.MedCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Signed dot products. Partial sums and products are computed modulo
$2^{64}$. Bounds on the two sums of squares recover the integer total. -/
namespace Strichartz.Med
open Finset Free.Stability.Hermite

private theorem fold_int (n : ℕ) (f : ℕ → ℤ)
    (t : ∀ i, i < n → ℤ → ℤ) (h : ∀ i hi z, t i hi z = z + f i) (z : ℤ) :
    n.fold t z = z + ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ,h,ih (fun i hi z => t i (by omega) z) (by intros; apply h),
      sum_range_succ,add_assoc]

private theorem fold_mod (n : ℕ) (f : ℕ → ℤ)
    (t : ∀ i, i < n → Int64 → Int64)
    (h : ∀ i hi z, (t i hi z).toInt = (z.toInt + f i).bmod (2^64)) (z : Int64) :
    (n.fold t z).toInt = (z.toInt + ∑ i ∈ range n, f i).bmod (2^64) := by
  induction n with
  | zero =>
    simp only [Nat.fold_zero,range_zero,sum_empty,add_zero]
    exact (Int64.toInt_bmod _).symm
  | succ n ih =>
    rw [Nat.fold_succ,h,ih (fun i hi z => t i (by omega) z) (by intros; apply h),
      Int.bmod_add_bmod,sum_range_succ,add_assoc]

variable {a b : ℕ}

def cell (x : Grid a b) (i : Index) : ℤ := (gridAt a b x i.1 i.2).toInt

theorem norm_grid (x : Grid a b) :
    norm2 a b x = ∑ i ∈ box a b, cell x i ^ 2 := by
  rw [norm2,box,sum_product]
  refine (fold_int _ (fun i => ∑ j ∈ range (b+1), cell x (i,j)^2) _ ?_ 0).trans (zero_add _)
  intro i hi z
  refine fold_int _ _ _ ?_ _
  intro j hj t
  simp only [cell,gridAt,dif_pos (And.intro (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))]

theorem dot_mod (x y : Grid a b) :
    (dot a b x y).toInt = (∑ i ∈ box a b, cell x i * cell y i).bmod (2^64) := by
  rw [dot,box,sum_product]
  refine (fold_mod _ (fun i => ∑ j ∈ range (b+1), cell x (i,j)*cell y (i,j)) _ ?_ 0).trans
    (by simp)
  intro i hi z
  refine fold_mod _ _ _ ?_ _
  intro j hj t
  rw [Int64.toInt_add,Int64.toInt_mul,Int.add_bmod_bmod]
  simp only [cell,gridAt,dif_pos (And.intro (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))]

theorem dot_exact (x y : Grid a b)
    (hx : norm2 a b x ≤ 2^62) (hy : norm2 a b y ≤ 2^62) :
    (dot a b x y).toInt = ∑ i ∈ box a b, cell x i * cell y i := by
  rw [dot_mod]
  rw [norm_grid] at hx hy
  have pos := sum_le_sum (s:=box a b) (fun i _ =>
    (show 2*(cell x i*cell y i) ≤ cell x i^2 + cell y i^2 by
      nlinarith only [sq_nonneg (cell x i-cell y i)]))
  have neg := sum_le_sum (s:=box a b) (fun i _ =>
    (show -(2:ℤ)*(cell x i*cell y i) ≤ cell x i^2 + cell y i^2 by
      nlinarith only [sq_nonneg (cell x i+cell y i)]))
  rw [sum_add_distrib,← mul_sum] at pos neg
  apply Int.bmod_eq_of_le <;> norm_num <;> linarith only [hx,hy,pos,neg]

end Strichartz.Med
