module

public import Strichartz.LineFockShell
import all Strichartz.LineFockShell

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Normalized area limits for the level cutoffs and their squares. -/
noncomputable section
open MeasureTheory Real Filter Metric Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock.Admissible
open Projection Projection.Model Slice

variable {A : ℂ → ℂ} (h : Admissible A) {a r : ℝ}
include h

theorem cutoff_bounds (ha : 0 < a) (hr : a < r)
    {g : ℝ → ℝ} (hm : Measurable g) (h₀ : g 0 = 0) (h₁ : g 1 = 1)
    (hg : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g s ∧ g s ≤ 1) :
    tail A r ≤ (∫ z, g (cutoff a r (overlap A z)) ∂area) ∧
      (∫ z, g (cutoff a r (overlap A z)) ∂area) ≤ tail A a := by
  let S := fun t : ℝ => {z | t ≤ overlap A z}
  let f := fun z => g (cutoff a r (overlap A z))
  have hS (t : ℝ) : MeasurableSet (S t) := (isClosed_le continuous_const h.continuous).measurableSet
  have hI (t : ℝ) (ht : 0 < t) : Integrable ((S t).indicator (1 : ℂ → ℝ)) area :=
    (integrable_indicator_iff (hS _)).mpr (integrableOn_const (h.integrable.measure_ge_lt_top ht).ne)
  have hf (z : ℂ) : 0 ≤ f z ∧ f z ≤ 1 :=
    hg _ (cutoff_nonneg hr _) (cutoff_le_one hr _)
  have hlo (z : ℂ) : (S r).indicator (1 : ℂ → ℝ) z ≤ f z := by
    by_cases hz : z ∈ S r
    · rw [indicator_of_mem hz]
      unfold f
      rw [cutoff_one hr hz,h₁]
      exact le_rfl
    · rw [indicator_of_notMem hz]
      exact (hf z).1
  have hhi (z : ℂ) : f z ≤ (S a).indicator (1 : ℂ → ℝ) z := by
    by_cases hz : z ∈ S a
    · rw [indicator_of_mem hz]
      exact (hf z).2
    · rw [indicator_of_notMem hz]
      unfold f
      rw [cutoff_zero (le_of_not_ge hz),h₀]
  have hf' : Measurable f :=
    hm.comp ((cutoff_contDiff a r).continuous.measurable.comp h.continuous.measurable)
  have hi : Integrable f area := (hI a ha).mono' hf'.aestronglyMeasurable (by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hf z).1]
    exact hhi z)
  exact ⟨(integral_indicator_one (μ := area) (hS r)).symm.trans_le
    (integral_mono (hI r (ha.trans hr)) hi hlo),
    (integral_mono hi (hI a ha) hhi).trans_eq (integral_indicator_one (hS a))⟩

theorem cutoff_general (ha : 0 < a)
    {g : ℝ → ℝ} (hm : Measurable g) (h₀ : g 0 = 0) (h₁ : g 1 = 1)
    (hg : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g s ∧ g s ≤ 1) :
    Tendsto (fun r => ∫ z, g (cutoff a r (overlap A z)) ∂area)
      (𝓝[>] a) (𝓝 (tail A a)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_of_tendsto_nhds (h.tail_continuous ha).tendsto)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.cutoff_bounds ha hr hm h₀ h₁ hg).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.cutoff_bounds ha hr hm h₀ h₁ hg).2

theorem cutoff_limit (ha : 0 < a) :
    Tendsto (fun r => ∫ z, cutoff a r (overlap A z) ∂area)
      (𝓝[>] a) (𝓝 (tail A a)) := by
  simpa only [id_eq] using
    h.cutoff_general ha (g := fun t : ℝ => t) measurable_id rfl rfl
      (fun _ h₀ h₁ => ⟨h₀,h₁⟩)

theorem cutoff_sq_limit (ha : 0 < a) :
    Tendsto (fun r => ∫ z, (cutoff a r (overlap A z))^2 ∂area)
      (𝓝[>] a) (𝓝 (tail A a)) := by
  refine h.cutoff_general ha (g := fun t => t^2) (by fun_prop) (by norm_num) (by norm_num) ?_
  intro s h₀ h₁
  exact ⟨sq_nonneg _,by nlinarith only [h₀,h₁]⟩

end Strichartz.Free.Gauss.Line.Fock.Admissible
