module

public import Strichartz.TTSection
import all Strichartz.TTSection
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import all Mathlib.MeasureTheory.Measure.SeparableMeasure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The backwards propagation of spacetime test functions into L²

Distances to fixed vectors are spatial integrals. This proves strong
measurability directly, without choosing compatible representatives
of an uncountable family of L² equivalence classes.
-/
noncomputable section
open MeasureTheory Metric TopologicalSpace
open scoped InnerProductSpace Topology
namespace Strichartz.Free.TimeCut

private theorem measurable_from_distances {X : Type} [MetricSpace X]
    [SecondCountableTopology X] (f : ℝ → X)
    (h : ∀ y, Measurable (fun t => dist (f t) y)) : StronglyMeasurable f := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro u hu
  have hi : ∀ x ∈ u, ∃ r, 0 < r ∧ ball x r ⊆ u := Metric.isOpen_iff.mp hu
  choose! r hr hs using hi
  obtain ⟨s,hu',hc,hc'⟩ := countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := u) (fun x hx => mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds x (hr x hx)))
  have he : u = ⋃ x ∈ s, ball x (r x) := le_antisymm hc'
    (Set.iUnion₂_subset fun x hx => hs x (hu' hx))
  rw [he]
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.biUnion hc (fun x _ => measurableSet_lt (h x) measurable_const)

variable {g : ℝ × R3 → ℂ} (h : TimeCut g)

def backward (h : TimeCut g) (t : ℝ) : H := flow (-t) (h.testSlice t)

theorem flow_backward (t : ℝ) : flow t (h.backward t) = h.testSlice t := by
  rw [backward,← flow_add,add_neg_cancel,flow_zero]

theorem dist_backward_sq (v : H) (t : ℝ) :
    dist (h.backward t) v ^ 2 = ∫ x, ‖g (t,x)-rep v (t,x)‖^2 := by
  rw [dist_eq_norm,← (DimFlow.evolve (E := R3) t).norm_map (h.backward t - v),map_sub]
  change ‖flow t (h.backward t) - flow t v‖^2 = _
  rw [flow_backward,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h.testSlice t) (flow t v),h.testSlice_ae t,
    (Strichartz.Space.spacetimeVersion (continuous_flow v)).choose_spec.2 t] with x hx ha hb
  change rep v (t,x) = flow t v x at hb
  rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,ha,hb]

theorem backward_meas : StronglyMeasurable h.backward := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  apply measurable_from_distances
  intro v
  have hm : Measurable (rep v) :=
    (Strichartz.Space.spacetimeVersion (continuous_flow v)).choose_spec.1
  have hm' : Measurable (fun t => ∫ x, ‖g (t,x)-rep v (t,x)‖^2) :=
    ((h.meas.sub hm).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν := volume) |>.measurable
  simpa only [← h.dist_backward_sq, Real.sqrt_sq dist_nonneg] using hm'.sqrt

theorem backward_integrable : Integrable h.backward := by
  have hi : Integrable (fun t => ‖h.backward t‖^2) := by
    have h2 : Integrable (fun z => ‖g z‖^2) (volume.prod volume) := by
      simpa using h.power_integrable (by norm_num : (0 : ℝ) < 2)
    refine h2.integral_prod_left.congr (.of_forall fun t => ?_)
    change (∫ x, ‖g (t,x)‖^2) = ‖h.backward t‖^2
    rw [backward,flow_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.testSlice_ae t] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
  have hm := (memLp_two_iff_integrable_sq_norm h.backward_meas.aestronglyMeasurable).mpr hi
  obtain ⟨r,_,hr⟩ := h.box
  apply memLp_one_iff_integrable.mp
  refine hm.mono_exponent_of_measure_support_ne_top (s := closedBall 0 r) ?_
    (isCompact_closedBall (0 : ℝ) r).measure_lt_top.ne (by norm_num)
  intro t ht
  have hz : h.testSlice t = 0 := by
    apply Lp.ext
    filter_upwards [h.testSlice_ae t,Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx hzero
    rw [hx,hzero]
    by_contra hne
    apply ht
    rw [mem_closedBall,dist_zero_right]
    exact (norm_fst_le (t,x)).trans (hr (t,x) hne)
  rw [backward,hz]
  exact (DimFlow.evolve (E := R3) (-t)).map_zero

end Strichartz.Free.TimeCut
