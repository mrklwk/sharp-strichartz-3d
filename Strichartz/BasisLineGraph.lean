module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import all Mathlib.Analysis.InnerProductSpace.l2Space

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two families with equal Gram kernels determine a linear isometry
when the source family is total. Use the closed span of the paired
generators as the graph of this map. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  {ι : Type*}

theorem onto_of_total {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    (g : ι → E) (ht : ∀ v, (∀ z, ⟪v,g z⟫_ℂ = 0) → v = 0)
    (L : D →ₗᵢ[ℂ] E) (h : ∀ z, g z ∈ Set.range L) : Function.Surjective L := by
  haveI hc : IsClosed (L.toLinearMap.range : Set E) := L.isometry.isClosedEmbedding.isClosed_range
  haveI : CompleteSpace L.toLinearMap.range := IsClosed.completeSpace_coe
  apply (LinearMap.range_eq_top (f := L.toLinearMap)).mp
  rw [← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
  intro v hv
  apply ht v
  intro z
  exact Submodule.inner_left_of_mem_orthogonal (h z) hv

theorem isometry_of_gram (g : ι → E) (u : ι → F)
    (hg : ∀ z w, ⟪g z,g w⟫_ℂ = ⟪u z,u w⟫_ℂ)
    (ht : ∀ v, (∀ z, ⟪v,g z⟫_ℂ = 0) → v = 0) :
    ∃ L : E →ₗᵢ[ℂ] F, ∀ z, L (g z) = u z := by
  let S := Set.range (fun z => (g z,u z))
  let A := Submodule.span ℂ S
  have he (x y : E × F) (hx : x ∈ A) (hy : y ∈ A) :
      ⟪x.1,y.1⟫_ℂ = ⟪x.2,y.2⟫_ℂ := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => ⟪x.1,y.1⟫_ℂ = ⟪x.2,y.2⟫_ℂ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
      exact hg z w
    · intros; simp
    · intros; simp
    · intro x y z _ _ _ h k
      simp [inner_add_left,h,k]
    · intro x y z _ _ _ h k
      simp [inner_add_right,h,k]
    · intro c x y _ _ h
      simp [inner_smul_left,h]
    · intro c x y _ _ h
      simp [inner_smul_right,h]
  let G := A.topologicalClosure
  have hn : (G : Set (E × F)) ⊆ {x | ‖x.1‖ = ‖x.2‖} := by
    refine closure_minimal (s := (A : Set (E × F))) ?_
      (isClosed_eq continuous_fst.norm continuous_snd.norm)
    intro x hx
    have h := he x x hx hx
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    change ‖x.1‖ = ‖x.2‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change (↑‖x.1‖ : ℂ)^2 = (↑‖x.2‖ : ℂ)^2 at h
    exact_mod_cast h
  let P : G →ₗᵢ[ℂ] E :=
    { toLinearMap := (LinearMap.fst ℂ E F).comp G.subtype
      norm_map' := fun x => by
        change ‖x.val.1‖ = ‖x.val‖
        rw [Prod.norm_def,show ‖x.val.1‖ = ‖x.val.2‖ from hn x.property,max_self] }
  let Q : G →ₗᵢ[ℂ] F :=
    { toLinearMap := (LinearMap.snd ℂ E F).comp G.subtype
      norm_map' := fun x => by
        change ‖x.val.2‖ = ‖x.val‖
        rw [Prod.norm_def,show ‖x.val.1‖ = ‖x.val.2‖ from hn x.property,max_self] }
  let d : ι → G := fun z => ⟨(g z,u z), A.le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self z))⟩
  haveI hclosed : IsClosed (G : Set (E × F)) := A.isClosed_topologicalClosure
  letI hcomp : CompleteSpace G := IsClosed.completeSpace_coe (s := (G : Set (E × F)))
  let e := LinearIsometryEquiv.ofSurjective P (@onto_of_total E _ _ _ ι G _ _ hcomp g ht P fun z => ⟨d z,rfl⟩)
  refine ⟨Q.comp e.symm.toLinearIsometry,fun z => ?_⟩
  change Q (e.symm (e (d z))) = Q (d z)
  rw [e.symm_apply_apply]

end Strichartz.Free.Gauss.Line.Fock.Basis
