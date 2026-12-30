module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import all Mathlib.Analysis.InnerProductSpace.Projection.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Transport of projected inner products by Gram identities
Finite linear combinations have corresponding test vectors of equal
norm. The resulting Cauchy bound passes to each closed span. Applying
it in both directions gives equality of norms and then polarization.
-/
noncomputable section
open Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Collision
variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : α → H} {D : Set α}

def Matched (D : Set α) (A B : α → H) (x y : H) : Prop :=
  ∀ i ∈ D, ⟪A i,x⟫_ℂ = ⟪B i,y⟫_ℂ

private theorem matched_test (hg : ∀ i ∈ D, Matched D A B (A i) (B i))
    {u : H} (hu : u ∈ span ℂ (A '' D)) :
    ∃ v : H, Matched D A B u v ∧ ∀ x y, Matched D A B x y → ⟪u,x⟫_ℂ = ⟪v,y⟫_ℂ := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,rfl⟩ := hz
    exact ⟨B i,hg i hi,fun _ _ h => h i hi⟩
  | zero =>
    refine ⟨0,fun _ _ => by simp,fun _ _ _ => by simp⟩
  | add u u' _ _ h h' =>
    obtain ⟨v,hv,he⟩ := h
    obtain ⟨v',hv',he'⟩ := h'
    refine ⟨v+v',fun i hi => ?_,fun x y hxy => ?_⟩
    · rw [inner_add_right,inner_add_right,hv i hi,hv' i hi]
    · rw [inner_add_left,inner_add_left,he _ _ hxy,he' _ _ hxy]
  | smul c u _ h =>
    obtain ⟨v,hv,he⟩ := h
    refine ⟨c • v,fun i hi => ?_,fun x y hxy => ?_⟩
    · rw [inner_smul_right,inner_smul_right,hv i hi]
    · rw [inner_smul_left,inner_smul_left,he _ _ hxy]

private theorem matched_le (hg : ∀ i ∈ D, Matched D A B (A i) (B i))
    {x y : H} (h : Matched D A B x y)
    (hx : x ∈ (span ℂ (A '' D)).topologicalClosure) : ‖x‖ ≤ ‖y‖ := by
  have hm : ∀ u ∈ span ℂ (A '' D), ‖⟪u,x⟫_ℂ‖ ≤ ‖u‖ * ‖y‖ := by
    intro u hu
    obtain ⟨v,hv,he⟩ := matched_test hg hu
    have hvu : ‖u‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ u,
        @InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ v,he _ _ hv]
    rw [he _ _ h,hvu]
    exact norm_inner_le_norm _ _
  have hd : IsClosed {u : H | ‖⟪u,x⟫_ℂ‖ ≤ ‖u‖ * ‖y‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hb : ‖⟪x,x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ :=
    closure_minimal (s := (↑(span ℂ (A '' D)) : Set H)) (fun u hu => hm u hu) hd hx
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm] at hb
  rcases (norm_nonneg x).eq_or_lt with hz|hp
  · exact hz ▸ norm_nonneg y
  · exact le_of_mul_le_mul_left hb hp

theorem matched_norm (hg : ∀ i ∈ D, Matched D A B (A i) (B i))
    {x y : H} (h : Matched D A B x y)
    (hx : x ∈ (span ℂ (A '' D)).topologicalClosure)
    (hy : y ∈ (span ℂ (B '' D)).topologicalClosure) : ‖x‖ = ‖y‖ :=
  le_antisymm (matched_le hg h hx)
    (matched_le (B := A) (fun i hi j hj => (hg i hi j hj).symm)
      (fun i hi => (h i hi).symm) hy)

end Strichartz.Free.Collision
