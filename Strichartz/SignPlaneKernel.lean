module

public import Strichartz.ProjectFactor
import all Strichartz.ProjectFactor
public import Mathlib.Analysis.SpecificLimits.Normed
import all Mathlib.Analysis.SpecificLimits.Normed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The rational Laguerre block after removing its diagonal similarity.
It is an overlap of two binomial probability laws. -/
noncomputable section
open Finset Real
namespace Strichartz.Projection.Schur

def m : ℝ := 71057/100000
def s : ℝ := 32138/100000
def R : ℝ := 511/1000
def Q : ℝ := 7753/10000
def q : ℝ := 107/307
def y : ℝ := 93/193

def atom (p : ℝ) (i k : ℕ) := (i.choose k : ℝ) * p^(i-k) * (1-p)^k

def entry (p : ℝ) (l i j : ℕ) :=
  ∑ t ∈ range (i+1), atom p i t * atom p (j+l) (t+l)

def C (l i : ℕ) : ℝ := (i+l).choose l
def b (k : ℕ) : ℝ := ((2*k).choose k : ℝ)/4^k

theorem atom_nn {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (i k : ℕ) : 0 ≤ atom p i k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hu) _)

theorem atom_eq_zero {i k : ℕ} (h : i < k) (p : ℝ) : atom p i k = 0 := by
  simp [atom,Nat.choose_eq_zero_of_lt h]

theorem atom_sum (p : ℝ) (i : ℕ) : ∑ t ∈ range (i+1), atom p i t = 1 := by
  have h := add_pow (1-p) p i
  rw [sub_add_cancel,one_pow] at h
  rw [← h.symm]
  exact sum_congr rfl fun k _ => by unfold atom;ring

theorem atom_step (p : ℝ) (i k : ℕ) :
    atom p (i+1) (k+1) = (1-p)*atom p i k + p*atom p i (k+1) := by
  rcases lt_or_ge k i with h|h
  · unfold atom
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ (1-p),
      show i-k=i-(k+1)+1 by omega,pow_succ p]
    ring
  · rcases h.eq_or_lt with h|h
    · subst k
      rw [atom_eq_zero (Nat.lt_succ_self _) p]
      simp [atom,pow_succ,mul_comm]
    · rw [atom_eq_zero (by omega : i+1 < k+1),atom_eq_zero h,atom_eq_zero (by omega : i < k+1)]
      simp

theorem atom_persistent {p a : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {i n : ℕ} (hn : n ≤ i) (ha : ∀ k ≤ n, atom p n k ≤ a) :
    ∀ k, atom p i k ≤ a := by
  induction i, hn using Nat.le_induction with
  | base =>
    intro k
    rcases le_or_gt k n with h|h
    · exact ha k h
    · rw [atom_eq_zero h]
      exact (atom_nn hp hu n 0).trans (ha 0 (Nat.zero_le _))
  | succ i _ ih =>
    rintro (_|k)
    · have he : atom p (i+1) 0 = p * atom p i 0 := by simp [atom,pow_succ,mul_comm]
      rw [he]
      exact (mul_le_of_le_one_left (atom_nn hp hu i 0) hu).trans (ih _)
    · rw [atom_step]
      linarith only [mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left (ih (k+1)) hp]

theorem entry_short (p : ℝ) (l i j : ℕ) : entry p l i j =
    ∑ t ∈ range (min i j+1), atom p i t * atom p (j+l) (t+l) := by
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro t ht hv
  simp only [mem_range] at ht hv
  rw [atom_eq_zero (by omega : j+l < t+l),mul_zero]

theorem entry_nn {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (l i j : ℕ) :
    0 ≤ entry p l i j := sum_nonneg fun _ _ =>
  mul_nonneg (atom_nn hp hu _ _) (atom_nn hp hu _ _)

theorem entry_max {p a : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {n l j : ℕ} (h : n ≤ j+l) (ha : ∀ k ≤ n, atom p n k ≤ a) (i : ℕ) :
    entry p l i j ≤ a := by
  calc
    _ ≤ ∑ t ∈ range (i+1), atom p i t * a :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (atom_persistent hp hu h ha _) (atom_nn hp hu _ _)
    _ = a := by rw [← sum_mul,atom_sum,one_mul]

theorem atom_tail {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) (l t n : ℕ) :
    ∑ j ∈ range (n+1), atom p (j+l) (t+l) ≤ 1/(1-p) := by
  have hpos : 0 < 1-p := sub_pos.mpr hu
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (t+l)
    (by rw [Real.norm_eq_abs,abs_of_nonneg hp];exact hu : ‖p‖ < 1)).mul_right ((1-p)^(t+l))
  have he : 1/(1-p)^(t+l+1)*(1-p)^(t+l) = 1/(1-p) := by
    rw [pow_succ];field_simp
  rw [he] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n+1 ≤ t+(n+1)))
    (fun _ _ _ => atom_nn hp hu.le _ _)) ?_
  rw [sum_range_add,sum_eq_zero (fun j hj => atom_eq_zero
    (show j+l < t+l by have := mem_range.mp hj;omega) p),zero_add]
  have hb := h.summable.sum_le_tsum (range (n+1)) (fun k _ => by positivity)
  rw [h.tsum_eq] at hb
  simp only [atom,show ∀ k : ℕ, t+k+l = k+(t+l) from fun k => by omega,
    Nat.add_sub_cancel] 
  exact hb

theorem row_bound {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) (l i n : ℕ) :
    ∑ j ∈ range (n+1), entry p l i j ≤ 1/(1-p) := by
  unfold entry
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range (i+1), atom p i t * (1/(1-p)) := by
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (atom_tail hp hu l t n) (atom_nn hp hu.le _ _)
    _ = _ := by rw [← sum_mul,atom_sum,one_mul]

theorem entry_comm (p : ℝ) (l i j : ℕ) :
    C l i * entry p l i j = C l j * entry p l j i := by
  rw [entry_short,entry_short,min_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have he (k : ℕ) : C l k * k.choose t = ((k+l).choose (t+l):ℝ) * (t+l).choose l := by
    unfold C
    have h := (Nat.choose_mul (n := k+l) (show l ≤ t+l by omega)).symm
    simp only [Nat.add_sub_cancel] at h
    exact_mod_cast h
  simp only [atom,Nat.add_sub_add_right,pow_add]
  linear_combination
    ((j+l).choose (t+l) * p^(i-t) * p^(j-t) * (1-p)^t * (1-p)^t * (1-p)^l) * he i -
    ((i+l).choose (t+l) * p^(i-t) * p^(j-t) * (1-p)^t * (1-p)^t * (1-p)^l) * he j

theorem C_pos (l i : ℕ) : 0 < C l i := by
  unfold C
  exact_mod_cast Nat.choose_pos (show l ≤ i+l by omega)

theorem b_pos (k : ℕ) : 0 < b k := by
  unfold b
  exact div_pos (by exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)) (by positivity)

end Strichartz.Projection.Schur
