module

public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor
public import Strichartz.PuritySwapMap
import all Strichartz.PuritySwapMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Swap coefficients are invariant under a product of unitaries

Only the two vectors in the swapped tensor need a density argument.
The other two are arbitrary throughout.
-/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.ProductL2

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

private theorem swap_test
    (a b : Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)))
    (L M : Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] Lp ℂ 2 ((μ.prod ν).prod (μ.prod ν)))
    (hL : Continuous L) (hM : Continuous M)
    (x : Lp ℂ 2 (μ.prod ν))
    (ht : ∀ p q, ⟪a,swap (L (tensor p q))⟫_ℂ = ⟪b,swap (M (tensor p q))⟫_ℂ) :
    ⟪a,swap (L x)⟫_ℂ = ⟪b,swap (M x)⟫_ℂ := by
  let T := span ℂ (Set.range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2))
  have hx : x ∈ T.topologicalClosure := by
    unfold T
    rw [total μ ν]
    exact mem_top
  let K := {u | ⟪a,swap (L u)⟫_ℂ = ⟪b,swap (M u)⟫_ℂ}
  have hc : IsClosed K := isClosed_eq
    (continuous_const.inner ((swapMap μ ν).continuous.comp hL))
    (continuous_const.inner ((swapMap μ ν).continuous.comp hM))
  refine closure_minimal (s := (↑T : Set (Lp ℂ 2 (μ.prod ν)))) ?_ hc hx
  intro u hu
  change u ∈ span ℂ (Set.range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => tensor p.1 p.2)) at hu
  change ⟪a,swapMap μ ν (L u)⟫_ℂ = ⟪b,swapMap μ ν (M u)⟫_ℂ
  induction hu using span_induction with
  | mem v hv =>
    obtain ⟨⟨p,q⟩,rfl⟩ := hv
    exact ht p q
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add,inner_add_right,hv,hw]
  | smul c v _ hv => simp only [map_smul,inner_smul_right,hv]

theorem unitary_swap (U : Lp ℂ 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν))
    (P : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (Q : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hU : ∀ p q, U (tensor p q) = tensor (P p) (Q q))
    (a b c d : Lp ℂ 2 (μ.prod ν)) :
    ⟪tensor (U a) (U b),swap (tensor (U c) (U d))⟫_ℂ =
      ⟪tensor a b,swap (tensor c d)⟫_ℂ := by
  let T := tensorMap (μ.prod ν) (μ.prod ν)
  have h₁ (u : Lp ℂ 2 (μ.prod ν)) : Continuous (T.flip u) :=
    (continuous_tensor _ _).comp (continuous_id.prodMk continuous_const)
  have h₂ (u : Lp ℂ 2 (μ.prod ν)) : Continuous (T u) :=
    (continuous_tensor _ _).comp (continuous_const.prodMk continuous_id)
  refine swap_test (tensor (U a) (U b)) (tensor a b) ((T.flip (U d)).comp U.toLinearMap)
    (T.flip d) ((h₁ (U d)).comp U.continuous) (h₁ d) c ?_
  intro p q
  refine swap_test (tensor (U a) (U b)) (tensor a b) ((T (U (tensor p q))).comp U.toLinearMap)
    (T (tensor p q)) ((h₂ _).comp U.continuous) (h₂ _) d ?_
  intro r s
  change ⟪tensor (U a) (U b),swap (tensor (U (tensor p q)) (U (tensor r s)))⟫_ℂ =
      ⟪tensor a b,swap (tensor (tensor p q) (tensor r s))⟫_ℂ
  rw [hU,hU,swap_tensor,swap_tensor,inner_tensor,inner_tensor,← hU,← hU,
      U.inner_map_map,U.inner_map_map]

end Strichartz.ProductL2
