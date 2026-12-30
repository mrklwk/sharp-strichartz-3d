module

public import Strichartz.MedCache
import all Strichartz.MedCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An integer elimination step bounds the exact Schur complement.
Subtracting the number of remaining indices on the diagonal absorbs
every rounding error. -/
noncomputable section
namespace Strichartz.Med
open Finset

def form (n : ℕ) (A : Mat) (u : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, (A i j:ℝ)*u i*u j

theorem rounded {a b d : ℤ} (hd : 0 < d) (x y : ℝ) :
    (a:ℝ)*b/d*x*y ≤ (↑(a*b/d):ℝ)*x*y + (x^2+y^2)/2 := by
  have hh : (0:ℝ) < d := by exact_mod_cast hd
  have h : 0 ≤ (a:ℝ)*b/d - (↑(a*b/d):ℝ) := by
    rw [sub_nonneg,le_div_iff₀ hh]
    exact_mod_cast Int.ediv_mul_le (a*b) hd.ne'
  have h' : (a:ℝ)*b/d - (↑(a*b/d):ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add,div_le_iff₀ hh]
    have he := Int.emod_add_mul_ediv (a*b) d
    have hf := Int.emod_lt_of_pos (a*b) hd
    exact_mod_cast (show a*b ≤ (1+(a*b/d))*d by linarith only [he,hf])
  have hb : (x*y) ≤ (x^2+y^2)/2 := by nlinarith only [sq_nonneg (x-y)]
  linarith only [mul_le_mul_of_nonneg_right hb h,
    mul_le_mul_of_nonneg_right h' (show 0 ≤ (x^2+y^2)/2 by positivity)]

theorem schur_step (n : ℕ) (A : Mat) (u : ℕ → ℝ) (hd : 0 < A n n) :
    form n (update A n) u + (∑ i ∈ range n, (A i n:ℝ)*u i)^2/(A n n:ℝ) ≤ form n A u := by
  have h := sum_le_sum (s:=range n) fun i _ => sum_le_sum (s:=range n) fun j _ =>
    rounded (a:=A i n) (b:=A j n) hd (u i) (u j)
  have he : (∑ i ∈ range n, (A i n:ℝ)*u i)^2/(A n n:ℝ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (A i n:ℝ)*(A j n:ℝ)/A n n*u i*u j := by
    rw [sq,sum_mul_sum]
    simp only [sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hw : (∑ i ∈ range n, ∑ j ∈ range n, (u i^2+u j^2)/2) =
      (n:ℝ)*(∑ i ∈ range n, u i^2) := by
    simp only [← sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
    ring
  have hv : (∑ i ∈ range n, ∑ j ∈ range n, (↑(if i=j then (n:ℤ) else 0):ℝ)*u i*u j) =
      (n:ℝ)*(∑ i ∈ range n, u i^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · simp [sq,mul_assoc]
    intro j _ hj
    simp [Ne.symm hj]
  simp only [sum_add_distrib] at h
  rw [hw] at h
  rw [he]
  simp only [form,update,Int.cast_sub,sub_mul,sum_sub_distrib]
  rw [hv]
  linarith only [h]


theorem sweep_sound (n : ℕ) (A : Mat)
    (hm : ∀ i ∈ range n, ∀ j ∈ range n, A i j = A j i)
    (hs : sweep n A = true) (u : ℕ → ℝ) : 0 ≤ form n A u := by
  induction n generalizing A with
  | zero => simp [form]
  | succ n ih =>
    rw [sweep,Bool.and_eq_true,decide_eq_true_eq,store_eq] at hs
    have hi : 0 ≤ form n (update A n) u := by
      apply ih _ _ hs.2
      intro i h j h'
      have he := hm i (mem_range_succ_iff.mpr (mem_range.mp h).le)
        j (mem_range_succ_iff.mpr (mem_range.mp h').le)
      rw [update,update,he,mul_comm (A i n)]
      simp only [eq_comm (a:=i) (b:=j)]
    have hq := schur_step n A u hs.1
    have hd : (0:ℝ) < A n n := by exact_mod_cast hs.1
    let z := ∑ i ∈ range n, (A i n:ℝ)*u i
    have h : form (n+1) A u = form n A u + 2*z*u n + A n n*u n*u n := by
      unfold form
      rw [sum_range_succ,sum_range_succ]
      have h₁ : (∑ i ∈ range n, ∑ j ∈ range (n+1), (A i j:ℝ)*u i*u j) =
          (∑ i ∈ range n, ∑ j ∈ range n, (A i j:ℝ)*u i*u j) + z*u n := by
        simp only [sum_range_succ,sum_add_distrib,z,← sum_mul]
      have h₂ : (∑ j ∈ range n, (A n j:ℝ)*u n*u j) = z*u n := by
        unfold z
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [hm n (by simp) j (mem_range_succ_iff.mpr (mem_range.mp hj).le)]
        ring
      rw [h₁,h₂]
      ring
    rw [h]
    have h' : 0 ≤ z^2/(A n n:ℝ) + 2*z*u n + A n n*u n*u n := by
      apply nonneg_of_mul_nonneg_right _ hd
      field_simp
      linarith only [sq_nonneg (z+A n n*u n)]
    unfold z at *
    linarith only [hi,hq,h']

end Strichartz.Med
