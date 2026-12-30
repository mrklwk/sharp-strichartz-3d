module

public import Strichartz.SwapCircleMean
import all Strichartz.SwapCircleMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthogonal projection by averaging

If a generating set is fixed by every map and the averages lie in its
closed span, the averages represent orthogonal projection.
-/
noncomputable section
open MeasureTheory Function Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.OrbitMean
variable {Θ X : Type} [MeasurableSpace Θ] [MeasurableSpace X]
  {ν : Measure Θ} [IsProbabilityMeasure ν] {μ : Measure X} [SigmaFinite μ]
  {R : Θ → X → X}

theorem fixed_mean (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Lp ℂ 2 μ}
    (hf : ∀ θ, Lp.compMeasurePreserving (R θ) (hp θ) f = f)
    (g : Lp ℂ 2 μ) : ⟪f,mean hm hp ν g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [← inner_mean]
  have h : ∀ θ, ⟪f,Lp.compMeasurePreserving (R θ) (hp θ) g⟫_ℂ = ⟪f,g⟫_ℂ := by
    intro θ
    have he : ⟪Lp.compMeasurePreserving (R θ) (hp θ) f,
        Lp.compMeasurePreserving (R θ) (hp θ) g⟫_ℂ = ⟪f,g⟫_ℂ :=
      (Lp.compMeasurePreservingₗᵢ ℂ _ (hp θ)).inner_map_map f g
    rw [hf θ] at he
    exact he
  simp only [h,integral_const,probReal_univ,one_smul]

theorem projection (hm : Measurable (uncurry R)) (hp : ∀ θ, MeasurePreserving (R θ) μ μ)
    {S : Set (Lp ℂ 2 μ)}
    (hf : ∀ f ∈ S, ∀ θ, Lp.compMeasurePreserving (R θ) (hp θ) f = f)
    (f g : Lp ℂ 2 μ) (hg : mean hm hp ν g ∈ (span ℂ S).topologicalClosure) :
    (∫ θ, ⟪f,Lp.compMeasurePreserving (R θ) (hp θ) g⟫_ℂ ∂ν) =
      ⟪(span ℂ S).topologicalClosure.starProjection f,
       (span ℂ S).topologicalClosure.starProjection g⟫_ℂ := by
  let K := (span ℂ S).topologicalClosure
  have he : K.starProjection g = mean hm hp ν g := by
    refine eq_starProjection_of_mem_orthogonal hg ?_
    rw [orthogonal_closure,mem_orthogonal]
    have hs : span ℂ S ≤ (ℂ ∙ (g-mean hm hp ν g))ᗮ := by
      apply span_le.mpr
      intro x hx
      rw [SetLike.mem_coe,mem_orthogonal_singleton_iff_inner_left,inner_sub_right,
        fixed_mean hm hp ν (hf x hx),sub_self]
    exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (hs hx)
  rw [inner_mean,he,K.inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hg]

end Strichartz.Free.OrbitMean
