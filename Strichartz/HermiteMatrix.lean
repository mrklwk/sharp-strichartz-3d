module

public import Strichartz.HermiteRotation
import all Strichartz.HermiteRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact orthogonality of the rectangular matrix of retained columns
and the binomial formula for each endpoint. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

abbrev Index := ℕ × ℕ

def box (a b : ℕ) := range (a+1) ×ˢ range (b+1)
def cols (a b : ℕ) := range (min a b+1)
def Z (a b : ℕ) (i : Index) (r : ℕ) := R a i.1 r * R b i.2 r

variable (a b : ℕ)

theorem orth {r : ℕ} (hr : r ∈ cols a b) (s : ℕ) :
    ∑ i ∈ box a b, Z a b i r * Z a b i s = if s=r then 1 else 0 := by
  have hm := le_min_iff.mp (mem_range_succ_iff.mp hr)
  rw [box,sum_product]
  have h (i j : ℕ) : Z a b (i,j) r * Z a b (i,j) s =
      R a i r * R a i s * (R b j r * R b j s) := by unfold Z; ring
  simp_rw [h,← mul_sum,← sum_mul]
  rw [R_orth _ _ _ hm.1,R_orth _ _ _ hm.2]
  split <;> simp

theorem vandermonde :
    ∑ i ∈ cols a b, a.choose i * b.choose i = (a+b).choose b := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans (sum_subset (s₂ := range (b+1)) (range_mono (by simp)) ?_) ?_
  · intro i hi hn
    have hi' := mem_range_succ_iff.mp hi
    have ha : a < i := by
      by_contra! h
      exact hn (mem_range_succ_iff.mpr (le_min h hi'))
    rw [Nat.choose_eq_zero_of_lt ha,zero_mul]
  · apply sum_congr rfl
    intro i hi
    rw [Nat.choose_symm (mem_range_succ_iff.mp hi)]

theorem edges (i : Index) (hi : i = (0,0) ∨ i = (a,b)) :
    ∑ r ∈ cols a b, Z a b i r ^ 2 = p (a+b) b / 2 := by
  have he : (∑ r ∈ cols a b, Z a b i r ^ 2) =
      (∑ r ∈ cols a b, (↑(a.choose r * b.choose r):ℝ))/2^(a+b) := by
    rw [sum_div]
    apply sum_congr rfl
    intro r hr
    have hm := le_min_iff.mp (mem_range_succ_iff.mp hr)
    rw [Z,mul_pow,pow_add,Nat.cast_mul,← div_mul_div_comm]
    rcases hi with rfl | rfl
    · exact congrArg₂ (· * ·) (R_edges a r hm.1).1 (R_edges b r hm.2).1
    · exact congrArg₂ (· * ·) (R_edges a r hm.1).2 (R_edges b r hm.2).2
  rw [he,← Nat.cast_sum,vandermonde,p]
  ring

def applyZ (u : ℕ → ℝ) (i : Index) := ∑ r ∈ cols a b, Z a b i r * u r
def adj (v : Index → ℝ) (r : ℕ) := ∑ i ∈ box a b, Z a b i r * v i

theorem pairing (v : Index → ℝ) (u : ℕ → ℝ) :
    ∑ i ∈ box a b, v i * applyZ a b u i = ∑ r ∈ cols a b, adj a b v r * u r := by
  simp only [applyZ,adj,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  ring

theorem left_inverse (u : ℕ → ℝ) (r : ℕ) (hr : r ∈ cols a b) :
    adj a b (applyZ a b u) r = u r := by
  simp only [adj,applyZ,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,orth a b hr,ite_mul,one_mul,zero_mul]
  simp [hr]

theorem isometry (u : ℕ → ℝ) :
    ∑ i ∈ box a b, applyZ a b u i ^ 2 = ∑ r ∈ cols a b, u r ^ 2 := by
  simp only [sq]
  rw [pairing]
  exact sum_congr rfl fun r hr => by rw [left_inverse a b u r hr]

theorem edge_bound (u : ℕ → ℝ) (i : Index) (hi : i=(0,0) ∨ i=(a,b)) :
    applyZ a b u i ^ 2 ≤ p (a+b) b/2 * ∑ r ∈ cols a b, u r^2 := by
  rw [← edges a b i hi]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Strichartz.Free.Stability.Hermite
