module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import all Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import all Mathlib.MeasureTheory.Function.LpSpace.Complete

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Jointly measurable representatives of continuous evolutions

At each scale we approximate the evolution by its values at a countable
dense set of times. A summable error bound gives convergence of the whole
sequence almost everywhere on each spatial slice. This keeps every time
slice, even when the exceptional spatial set depends on time.
-/

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace Strichartz.Space

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Geometrically fast approximation in norm suffices for almost everywhere
convergence of the chosen representatives, without extracting a subsequence. -/
private theorem ae_tendsto_geometric {u : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (h : ∀ n, dist (u n) v < (1/2 : ℝ)^n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  have hsum : Summable (fun n : ℕ => (1/2 : ℝ)^n) := summable_geometric_two
  have hu : Tendsto u atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (h n).le) hsum.tendsto_atTop_zero
  obtain ⟨s, hs, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let B (n : ℕ) := ENNReal.ofReal ((1/2 : ℝ)^n + (1/2 : ℝ)^n)
  have hB : ∑' n, B n ≠ ∞ := by
    unfold B
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.add hsum)]
    exact ENNReal.ofReal_ne_top
  have hbound (N n : ℕ) (hn : N ≤ n) : dist (u n) v < (1/2 : ℝ)^N :=
    (h n).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have hconv : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => u n x) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (f := fun n => ⇑(u n))
      (fun n => (Lp.stronglyMeasurable _).aestronglyMeasurable) (p := 2) (by norm_num) hB ?_
    intro N n m hn hm
    rw [← Lp.edist_def, edist_dist]
    unfold B
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact (dist_triangle_right (u n) (u m) v).trans_lt
      (add_lt_add (hbound N n hn) (hbound N m hm))
  filter_upwards [hconv, hsub] with x hx hx'
  obtain ⟨l, hl⟩ := hx
  have he : l = v x := tendsto_nhds_unique (hl.comp hs.tendsto_atTop) hx'
  exact he ▸ hl

/-- A continuous curve in complex L² has a jointly measurable representative
which represents the prescribed class at every time. No finiteness assumption
on the underlying measure is needed. -/
theorem spacetimeVersion {f : ℝ → Lp ℂ 2 μ} (hf : Continuous f) :
    ∃ g : ℝ × Ω → ℂ, Measurable g ∧ ∀ t : ℝ, (fun x => g (t,x)) =ᵐ[μ] ⇑(f t) := by
  classical
  let d := denseSeq ℝ
  let p (n : ℕ) (t : ℝ) (j : ℕ) := dist (f (d j)) (f t) < (1/2 : ℝ)^n
  have hex (n : ℕ) (t : ℝ) : ∃ j, p n t j := by
    have ho : IsOpen {r | dist (f r) (f t) < (1/2 : ℝ)^n} :=
      isOpen_lt (hf.dist continuous_const) continuous_const
    apply (denseRange_denseSeq ℝ).exists_mem_open ho
    exact ⟨t, by simp only [Set.mem_setOf_eq, dist_self]; positivity⟩
  let k (n : ℕ) (t : ℝ) := Nat.find (hex n t)
  have hk (n : ℕ) : Measurable (k n) := by
    apply measurable_find (hex n)
    intro j
    exact (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet
  let F (q : ℕ × Ω) := f (d q.1) q.2
  have hF : Measurable F := measurable_from_prod_countable_right
    (fun j => (Lp.stronglyMeasurable (f (d j))).measurable)
  let U (n : ℕ) (z : ℝ × Ω) := F (k n z.1, z.2)
  have hU (n : ℕ) : StronglyMeasurable (U n) :=
    (hF.comp (((hk n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun z => limUnder atTop (fun n => U n z),
    (StronglyMeasurable.limUnder hU).measurable, ?_⟩
  intro t
  have happrox (n : ℕ) : dist (f (d (k n t))) (f t) < (1/2 : ℝ)^n :=
    Nat.find_spec (hex n t)
  filter_upwards [ae_tendsto_geometric (u := fun n => f (d (k n t))) happrox] with x hx
  exact hx.limUnder_eq

end Strichartz.Space
