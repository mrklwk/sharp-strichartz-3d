module

public import Strichartz.TTData
import all Strichartz.TTData
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import all Mathlib.MeasureTheory.Function.LpSpace.Indicator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Spatial slices of bounded spacetime tests -/
noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace Strichartz.Free.TimeCut
variable {g : ℝ × R3 → ℂ} (h : TimeCut g)

include h in
theorem space (t : ℝ) : SpaceCut (fun x => g (t,x)) := by
  obtain ⟨a,ha,h₁⟩ := h.small
  obtain ⟨b,hb,h₂⟩ := h.large
  obtain ⟨r,_,h₃⟩ := h.box
  refine ⟨h.meas.comp (measurable_const.prodMk measurable_id),
    ⟨a,ha,fun x => h₁ (t,x)⟩,⟨b,hb,fun x => h₂ (t,x)⟩,?_⟩
  apply lt_of_le_of_lt (measure_mono _) ((isCompact_closedBall (0 : R3) r).measure_lt_top)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (norm_snd_le (t,x)).trans (h₃ (t,x) hx)

include h in
theorem spaceLp (t : ℝ) : MemLp (fun x => g (t,x)) 2 volume := by
  obtain ⟨b,_,hb⟩ := h.large
  have hm := (h.space t).meas.aestronglyMeasurable (μ := volume)
  exact (memLp_top_of_bound hm b (.of_forall fun x => hb (t,x))).mono_exponent_of_measure_support_ne_top
    (s := Function.support (fun x => g (t,x))) (fun x hx => not_ne_iff.mp hx)
    (h.space t).finite.ne le_top

def testSlice (h : TimeCut g) (t : ℝ) : H :=
  (h.spaceLp t).toLp (fun x => g (t,x))

theorem testSlice_ae (t : ℝ) : ⇑(h.testSlice t) =ᵐ[volume] fun x => g (t,x) :=
  (h.spaceLp t).coeFn_toLp

include h in
theorem power_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (fun z => ‖g z‖^p) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod,← memLp_one_iff_integrable]
  obtain ⟨r,_,hr⟩ := h.box
  obtain ⟨b,_,hb⟩ := h.large
  have hc : HasCompactSupport (fun z => ‖g z‖^p) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    apply hr
    intro he
    exact hz (by simp [he,Real.zero_rpow hp.ne'])
  refine hc.memLp_of_bound (h.meas.norm.pow_const p).aestronglyMeasurable (b^p)
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hb z) hp.le

def timeMass (g : ℝ × R3 → ℂ) (t : ℝ) := ∫ x, ‖g (t,x)‖^(10/7:ℝ)

include h in
theorem timeMass_meas : Measurable (timeMass g) :=
  (h.meas.norm.pow_const (10/7:ℝ)).stronglyMeasurable.integral_prod_right'
    (ν := volume) |>.measurable

theorem timeMass_nonneg (g : ℝ × R3 → ℂ) (t : ℝ) : 0 ≤ timeMass g t :=
  integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

include h in
theorem timeMass_integrable : Integrable (timeMass g) :=
  (h.power_integrable (by norm_num : (0:ℝ) < 10/7)).integral_prod_left

include h in
theorem timeMass_integral : (∫ t, timeMass g t) = ∫ z, ‖g z‖^(10/7:ℝ) := by
  rw [Measure.volume_eq_prod,integral_prod _ (h.power_integrable (by norm_num))]
  rfl

end Strichartz.Free.TimeCut
