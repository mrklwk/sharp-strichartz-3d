module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import all Mathlib.MeasureTheory.Function.AEEqOfIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Passing from identities on measurable sets to a density identity -/
noncomputable section
open MeasureTheory Filter
namespace Strichartz.ProductL2

theorem ae_hasSum_of_setIntegral {β ι : Type} [MeasurableSpace β] {ν : Measure β}
    [Countable ι] {F : ι → β → ℝ} {G : β → ℝ}
    (hf : ∀ i, Integrable (F i) ν) (hn : ∀ i y, 0 ≤ F i y) (hg : Integrable G ν)
    (h : ∀ S : Set β, MeasurableSet S →
      HasSum (fun i => ∫ y in S, F i y ∂ν) (∫ y in S, G y ∂ν)) :
    ∀ᵐ y ∂ν, HasSum (fun i => F i y) (G y) := by
  have hi (s : Finset ι) : Integrable (fun y => ∑ i ∈ s, F i y) ν :=
    integrable_finsetSum s (fun i _ => hf i)
  have hb : ∀ᵐ y ∂ν, ∀ s : Finset ι, ∑ i ∈ s, F i y ≤ G y := by
    apply ae_all_iff.mpr
    intro s
    apply ae_le_of_forall_setIntegral_le (hi s) hg
    intro S hS _
    rw [integral_finsetSum s (fun i _ => (hf i).integrableOn),← (h S hS).tsum_eq]
    exact (h S hS).summable.sum_le_tsum s (fun i _ => integral_nonneg (hn i))
  have hs : ∀ᵐ y ∂ν, Summable (fun i => F i y) :=
    hb.mono (fun y hy => summable_of_sum_le (fun i => hn i y) hy)
  have ht : Integrable (fun y => ∑' i, F i y) ν := by
    apply hg.mono'
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι)) (fun s => (hi s).1)
      exact hs.mono (fun _ hy => hy.hasSum)
    · filter_upwards [hb,hs] with y hy hsum
      rw [Real.norm_of_nonneg (tsum_nonneg (fun i => hn i y))]
      exact hsum.tsum_le_of_sum_le hy
  have he : (fun y => ∑' i, F i y) =ᵐ[ν] G := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ht hg
    intro S hS _
    apply HasSum.unique _ (h S hS)
    apply hasSum_integral_of_summable_integral_norm (fun i => (hf i).integrableOn)
    simpa only [Real.norm_of_nonneg (hn _ _)] using (h S hS).summable
  filter_upwards [hs,he] with y hs' he'
  rw [← he']
  exact hs'.hasSum

end Strichartz.ProductL2
