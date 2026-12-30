module

public import Strichartz.TTSection
import all Strichartz.TTSection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Absolute integrability of dual pairings on bounded test regions -/
noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace Strichartz.Free.TimeCut

private theorem rep_sq_finite (f : H) {s : Set ℝ} (hs : volume s ≠ ⊤) :
    Integrable (fun z => ‖rep f z‖^2) ((volume.restrict s).prod volume) := by
  have hm : Measurable (rep f) :=
    (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.1
  have ht (t : ℝ) : Integrable (fun x => ‖rep f (t,x)‖^2) ∧
      (∫ x, ‖rep f (t,x)‖^2) = ‖f‖^2 := by
    have he : (fun x => ‖rep f (t,x)‖^2) =ᵐ[volume] fun x => ‖flow t f x‖^2 := by
      filter_upwards [(Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.2 t]
        with x hx
      exact congrArg (fun w : ℂ => ‖w‖^2) hx
    refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp
      (Lp.memLp (flow t f))).congr he.symm,?_⟩
    rw [integral_congr_ae he,← flow_norm t f,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  refine (integrable_prod_iff (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable).mpr
    ⟨.of_forall fun t => (ht t).1,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (integrableOn_const hs (C := ‖f‖^2)).congr (.of_forall fun t => (ht t).2.symm)

theorem pairing_int {g : ℝ × R3 → ℂ} (h : TimeCut g) (f : H) :
    Integrable (fun z => star (g z) * rep f z) (volume.prod volume) := by
  obtain ⟨r,_,hr⟩ := h.box
  let s := closedBall (0 : ℝ) r ×ˢ (Set.univ : Set R3)
  have hi : MemLp g 2 (volume.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm h.meas.aestronglyMeasurable).mpr
    simpa using h.power_integrable (by norm_num : (0:ℝ) < 2)
  have hp : MemLp (rep f) 2 ((volume.prod volume).restrict s) := by
    have hm : Measurable (rep f) :=
      (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec.1
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    unfold s
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact rep_sq_finite f (isCompact_closedBall (0 : ℝ) r).measure_lt_top.ne
  have hh : IntegrableOn (fun z => star (g z) * rep f z) s (volume.prod volume) :=
    (hi.restrict s).star.integrable_mul hp
  refine (hh.integrable_indicator (measurableSet_closedBall.prod MeasurableSet.univ)).congr
    (.of_forall fun z => ?_)
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz]
  have hn : g z = 0 := by
    by_contra hne
    refine hz ⟨mem_closedBall.mpr ?_,Set.mem_univ _⟩
    rw [dist_zero_right]
    exact (norm_fst_le z).trans (hr z hne)
  simp [hz,hn]

end Strichartz.Free.TimeCut
