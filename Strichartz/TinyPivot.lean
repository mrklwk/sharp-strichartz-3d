module

public import Strichartz.TinyReflect
import all Strichartz.TinyReflect

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! For small matrices use exact Schur complements, checking symmetry
of each pivot row and restricting to the remaining principal block. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

open RatTest

variable {X : Type} [DecidableEq X]
def sweepList (K : Mat X) : List X → Bool
  | [] => true
  | x::xs => if 0 < K x x then
      xs.all (fun i => decide (K x i = K i x)) && sweepList (RatTest.step K x) xs
    else decide (K x x = 0) && xs.all (fun i => decide (K x i = 0 ∧ K i x = 0))
      && sweepList K xs

noncomputable section

def Extends (K : Mat X) (xs : List X) :=
  ∃ A : Mat X, Positive A ∧ ∀ i ∈ xs, ∀ j ∈ xs, A i j = K i j

theorem restrict (x : X) (A : Mat X) (ha : Positive A) :
    Positive (fun i j => if i=x ∨ j=x then 0 else A i j) := by
  have h := ha.pull id (fun i => if i=x then 0 else 1) (show (0:ℝ) ≤ 1 by norm_num)
  unfold Positive
  convert h using 1
  funext i j
  dsimp only [id_eq]
  split_ifs <;> simp_all

theorem expand {x : X} {xs : List X} {K : Mat X} (h : Extends (RatTest.step K x) xs)
    (hp : 0 < K x x) (hs : ∀ i ∈ xs, K x i = K i x) : Extends K (x::xs) := by
  obtain ⟨A,ha,he⟩ := h
  let B : Mat X := fun i j => if i=x then K j x else if j=x then K i x
    else A i j + K i x * K j x / K x x
  have hx (i : X) : B i x = K i x := by by_cases hi : i=x <;> simp [B,hi]
  have hy (j : X) : B x j = K j x := by simp [B]
  refine ⟨B,positive_step B x ?_,?_⟩
  · have hb : RatTest.step B x = fun i j => if i=x ∨ j=x then 0 else A i j := by
      rw [RatTest.step,if_pos (show 0 < B x x by rw [hx]; exact hp)]
      funext i j
      try dsimp only
      rw [hx,hx,hx]
      by_cases hi : i=x
      · subst i
        rw [hy,if_pos (Or.inl rfl)]
        field_simp
        ring
      by_cases hj : j=x
      · subst j
        rw [hx,if_pos (Or.inr rfl)]
        field_simp
        ring
      simp [B,hi,hj]
    rw [hb]
    exact restrict _ _ ha
  · intro i hi j hj
    simp only [List.mem_cons] at hi hj
    by_cases hi' : i=x
    · subst i
      rw [hy]
      rcases hj with rfl|hj
      · rfl
      exact (hs _ hj).symm
    by_cases hj' : j=x
    · subst j; exact hx i
    simp only [B,if_neg hi',if_neg hj',he _ (hi.resolve_left hi') _ (hj.resolve_left hj'),
      RatTest.step,if_pos hp,sub_add_cancel]

theorem extended {K : Mat X} {xs : List X} (h : sweepList K xs = true) : Extends K xs := by
  induction xs generalizing K with
  | nil => exact ⟨_,positive_zero,by simp⟩
  | cons x xs ih =>
    rw [sweepList] at h
    split at h
    · next hp =>
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      exact expand (ih h.2) hp h.1
    · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      obtain ⟨A,ha,he⟩ := ih h.2
      refine ⟨_,restrict x A ha,?_⟩
      intro i hi j hj
      simp only [List.mem_cons] at hi hj
      split
      · next hz =>
        rcases hz with rfl|rfl
        · rcases hj with rfl|hj
          · exact h.1.1.symm
          · exact (h.1.2 _ hj).1.symm
        · rcases hi with rfl|hi
          · exact h.1.1.symm
          · exact (h.1.2 _ hi).2.symm
      · next hz =>
        exact he _ (hi.resolve_left (fun hh => hz (.inl hh))) _
          (hj.resolve_left (fun hh => hz (.inr hh)))

end
end Strichartz.Free.Stability.Hermite.Squares
