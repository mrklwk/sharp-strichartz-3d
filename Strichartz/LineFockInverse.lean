module

public import Strichartz.LineFockCritical
import all Strichartz.LineFockCritical

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Real analytic one-dimensional maps pull back null sets to null
sets unless they are constant. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock

variable {f : ℝ → ℝ}

theorem real_zeros_countable (hd : AnalyticOnNhd ℝ f univ) (hn : ¬ ∀ z, f z = 0) :
    {z | f z = 0}.Countable := by
  haveI : DiscreteTopology {z | f z = 0} := by
    rw [discreteTopology_subtype_iff]
    intro z _
    apply bot_unique
    apply disjoint_iff_inf_le.mp
    rw [disjoint_principal_right]
    by_contra hp
    apply hn
    have h : ∃ᶠ w in 𝓝[≠] z, f w = 0 := hp
    exact fun w => hd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ z) h (mem_univ w)
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

theorem inverse_chart {g : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ f x) (hx : deriv f x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) : DifferentiableAt ℝ g (f x) := by
  have hd := ha.hasStrictDerivAt
  let G := HasStrictDerivAt.localInverse _ _ _ hd hx
  have hc : ContinuousAt G (f x) := (hd.to_localInverse hx).hasDerivAt.continuousAt
  have ht : Tendsto G (𝓝 (f x)) (𝓝 x) := by
    have hz : G (f x) = x := (hd.eventually_left_inverse hx).self_of_nhds
    simpa only [hz] using hc.tendsto
  refine ((hd.to_localInverse hx).hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [ht.eventually he,hd.eventually_right_inverse hx] with y hy h₁
  change g (f (G y)) = G y at hy
  change f (G y) = y at h₁
  rw [h₁] at hy
  exact hy

theorem real_preimage_null (ha : ∀ x, AnalyticAt ℝ f x) (hn : ¬ ∀ z, deriv f z = 0)
    {s : Set ℝ} (hs : volume s = 0) : ∀ᵐ x ∂volume, f x ∉ s := by
  let U (g : ℝ → ℝ) := interior {x | g (f x) = x}
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_interior)
  haveI : Countable T := hT
  have hc := real_zeros_countable (fun x _ => (ha x).deriv) hn
  have hz : ∀ᵐ x ∂volume, deriv f x ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using hc.measure_zero volume
  have hi (g : ℝ → ℝ) :
      ∀ᵐ x ∂volume, x ∉ g '' (s ∩ {y | DifferentiableAt ℝ g y}) := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq]
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · exact fun x hx => hx.2.differentiableWithinAt
    · exact measure_mono_null inter_subset_left hs
  filter_upwards [hz,ae_all_iff.mpr (fun g : T => hi g)] with x hx hi'
  intro hxs
  have hm : x ∈ ⋃ g, U g := by
    refine mem_iUnion.mpr ⟨HasStrictDerivAt.localInverse _ _ _ (ha x).hasStrictDerivAt hx,?_⟩
    exact mem_interior_iff_mem_nhds.mpr ((ha x).hasStrictDerivAt.eventually_left_inverse hx)
  rw [← he] at hm
  obtain ⟨g,hg,hU⟩ := mem_iUnion₂.mp hm
  have hh : x ∈ {z | g (f z) = z} := interior_subset hU
  exact hi' ⟨g,hg⟩ ⟨f x,⟨hxs,inverse_chart (ha x) hx (mem_interior_iff_mem_nhds.mp hU)⟩,
    hh⟩

end Strichartz.Free.Gauss.Line.Fock
