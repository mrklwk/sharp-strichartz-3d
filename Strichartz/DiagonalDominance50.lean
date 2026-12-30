module

public import Strichartz.Resolvent32
import all Strichartz.Resolvent32

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A weighted diagonal-dominance certificate for a real quadratic form. -/
noncomputable section
namespace Strichartz.Local50
open Finset
open Strichartz.Resolvent32
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pair_bound (a x y : ℝ) :
    0 ≤ |a| *(x^2+y^2)+2*a*x*y := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith only [mul_nonneg ha (sq_nonneg (x+y))]
  · rw [abs_of_nonpos ha]
    nlinarith only [mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg (x-y))]

theorem off_diagonal (A : I → I → ℝ) (hs : ∀ i j, A i j=A j i)
    (x : I → ℝ) :
    -(∑ i, (∑ j, |A i j|)*(x i)^2) ≤ form A x x := by
  have h := sum_nonneg (s:=univ) (fun i _ =>
    sum_nonneg (s:=univ) (fun j _ => pair_bound (A i j) (x i) (x j)))
  have he : (∑ i, ∑ j, (|A i j| *((x i)^2+(x j)^2)+2*A i j*x i*x j)) =
      2*(∑ i, (∑ j, |A i j|)*(x i)^2)+2*form A x x := by
    simp only [mul_add, sum_add_distrib]
    have hswap : (∑ i, ∑ j, |A i j| *(x j)^2) =
        ∑ i, ∑ j, |A i j| *(x i)^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hs j i]
    rw [hswap]
    have hi : (∑ i, ∑ j, |A i j| * (x i)^2) =
        ∑ i, (∑ j, |A i j|)*(x i)^2 := by simp only [sum_mul]
    have hj : (∑ i, ∑ j, 2*A i j*x i*x j) = 2*form A x x := by
      simp only [form,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [hi,hj]
    ring
  rw [he] at h
  linarith only [h]

theorem diagonal_dominance (A : I → I → ℝ) (hs : ∀ i j, A i j=A j i)
    (hd : ∀ i, (∑ j, if i=j then 0 else |A i j|) ≤ A i i)
    (x : I → ℝ) : 0 ≤ form A x x := by
  let B := fun i j => if i=j then 0 else A i j
  have hb : ∀ i j, B i j=B j i := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp only [B,if_neg h,if_neg (Ne.symm h),hs i j]
  have hz := off_diagonal B hb x
  have hc : (∑ i, (∑ j, |B i j|)*(x i)^2) ≤ ∑ i, A i i*(x i)^2 := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (x i))
    simpa only [B,apply_ite,abs_zero] using hd i
  have he : form A x x=form B x x+∑ i, A i i*(x i)^2 := by
    unfold form
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hij (j : I) : A i j*x i*x j =
        B i j*x i*x j + (if i=j then A i i*(x i)^2 else 0) := by
      by_cases h : i=j
      · subst j; simp only [B,if_true,zero_mul,zero_add]; ring
      · simp only [B,if_neg h,add_zero]
    simp_rw [hij]
    rw [sum_add_distrib]
    simp
  rw [he]
  linarith only [hz,hc]

theorem weighted_dominance (A : I → I → ℝ) (t : I → ℝ)
    (ht : ∀ i, 0<t i) (hs : ∀ i j, A i j=A j i)
    (hd : ∀ i, (∑ j, if i=j then 0 else |A i j| *t j) ≤ A i i*t i)
    (x : I → ℝ) : 0 ≤ form A x x := by
  let B := fun i j => A i j*t i*t j
  have hb : ∀ i j, B i j=B j i := by
    intro i j
    dsimp [B]
    rw [hs i j]
    ring
  have hc : ∀ i, (∑ j, if i=j then 0 else |B i j|) ≤ B i i := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hd i) (ht i).le
    calc
      _ = t i*(∑ j, if i=j then 0 else |A i j| *t j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases h : i=j
        · simp only [h,if_true,mul_zero]
        · simp only [B,if_neg h,abs_mul,abs_of_pos (ht i),abs_of_pos (ht j)]
          ring
      _ ≤ _ := by dsimp [B]; nlinarith only [h]
  have h := diagonal_dominance B hb hc (fun i => x i/t i)
  have he : form B (fun i => x i/t i) (fun i => x i/t i)=form A x x := by
    unfold form
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [B]
    field_simp [(ht i).ne', (ht j).ne']
  rw [he] at h
  exact h

#print axioms weighted_dominance
end Strichartz.Local50
