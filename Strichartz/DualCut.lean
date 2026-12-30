module

public import Strichartz.TTData
import all Strichartz.TTData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Dual tests obtained by truncating the norming functional -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.Free.DualCut
open Lens
abbrev Z := ℝ × R3
variable {u : Z → ℂ} {R c : ℝ}

def region (u : Z → ℂ) (R : ℝ) : Set Z :=
  {z | ‖z‖ ≤ R ∧ R⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ R}

theorem measured (h : Measurable u) (R : ℝ) : MeasurableSet (region u R) :=
  (measurableSet_le measurable_id.norm measurable_const).inter
    ((measurableSet_le measurable_const h.norm).inter
      (measurableSet_le h.norm measurable_const))

theorem finite (u : Z → ℂ) (R : ℝ) : volume (region u R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (show volume (Metric.closedBall (0 : Z) R) < ⊤ from measure_closedBall_lt_top)
  exact fun z hz => by simpa using hz.1

def weight (u : Z → ℂ) (R : ℝ) : Z → ℝ :=
  (region u R).indicator (fun z => density (u z))

theorem weight_nonneg (u : Z → ℂ) (R : ℝ) (z : Z) : 0 ≤ weight u R z := by
  unfold weight density
  exact Set.indicator_nonneg (fun x _ => by positivity) _

theorem weight_meas (h : Measurable u) (R : ℝ) : Measurable (weight u R) := by
  unfold weight density
  exact (h.norm.pow_const (10/3:ℝ)).indicator (measured h _)

theorem weight_int (h : Measurable u) (R : ℝ) : Integrable (weight u R) := by
  apply (memLp_one_iff_integrable.mp (memLp_indicator_const 1 (measured h R).nullMeasurableSet
    (R^(10/3:ℝ)) (Or.inr (finite u R).ne))).mono' (weight_meas h R).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (weight_nonneg _ _ _)]
  by_cases hz : z ∈ region u R
  · simp only [weight,Set.indicator_of_mem hz,density]
    exact Real.rpow_le_rpow (norm_nonneg _) hz.2.2 (by norm_num)
  · simp [weight,hz]

def test (u : Z → ℂ) (R c : ℝ) : Z → ℂ :=
  (region u R).indicator (fun z => (↑(c * ‖u z‖^(4/3:ℝ)):ℂ) * u z)

theorem test_norm (hR : 0 < R) (hc : 0 < c) {z : Z} (hz : z ∈ region u R) :
    ‖test u R c z‖ = c * ‖u z‖^(7/3:ℝ) := by
  have h : 0 < ‖u z‖ := (inv_pos.mpr hR).trans_le hz.2.1
  rw [test,Set.indicator_of_mem hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_assoc,show (7/3:ℝ)=4/3+1 by norm_num,Real.rpow_add h,Real.rpow_one]

theorem test_cut (h : Measurable u) (hR : 0 < R) (hc : 0 < c) : TimeCut (test u R c) := by
  have he (z) (hz : test u R c z ≠ 0) : z ∈ region u R := by
    by_contra hn
    exact hz (Set.indicator_of_notMem hn _)
  refine ⟨?_,⟨c*(R⁻¹)^(7/3:ℝ),by positivity,?_⟩,⟨c*R^(7/3:ℝ),by positivity,?_⟩,
    ⟨R,hR,fun z hz => (he z hz).1⟩⟩
  · unfold test
    apply Measurable.indicator _ (measured h R)
    fun_prop
  · intro z hz
    rw [test_norm hR hc (he z hz)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (he z hz).2.1 (by norm_num)) hc.le
  · intro z
    by_cases hz : test u R c z = 0
    · rw [hz,norm_zero]; positivity
    rw [test_norm hR hc (he z hz)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (he z hz).2.2 (by norm_num)) hc.le

end Strichartz.Free.DualCut
