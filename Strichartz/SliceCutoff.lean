module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import all Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import all Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all Mathlib.Analysis.Calculus.Deriv.MeanValue

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A C¹ cutoff from a to b, obtained by integrating a tent. -/
noncomputable section
open MeasureTheory Set
namespace Strichartz.Slice

def bump (a b t : ℝ) := max (min (t-a) (b-t)) 0

private theorem bump_cont (a b : ℝ) : Continuous (bump a b) := by
  unfold bump
  fun_prop

private theorem bump_nonneg (a b : ℝ) : 0 ≤ bump a b :=
  fun _ => le_max_right _ _

private theorem bump_zero {a b t : ℝ} (ht : t ∉ Ioo a b) : bump a b t = 0 := by
  unfold bump
  apply max_eq_right
  by_cases ha : a < t
  · have hb : b ≤ t := not_lt.mp (fun h => ht ⟨ha,h⟩)
    exact (min_le_right _ _).trans (sub_nonpos.mpr hb)
  · exact (min_le_left _ _).trans (sub_nonpos.mpr (le_of_not_gt ha))

private theorem bump_pos {a b t : ℝ} (ht : t ∈ Ioo a b) : 0 < bump a b t :=
  lt_of_lt_of_le (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (le_max_left _ _)

private theorem bump_int {a b : ℝ} (hab : a < b) :
    (∫ t, bump a b t) = (b-a)^2/4 := by
  have hs : Function.support (bump a b) ⊆ Ioc a b := by
    intro s h
    have hh : s ∈ Ioo a b := by_contra fun h' => h (bump_zero h')
    exact ⟨hh.1,hh.2.le⟩
  let c := (a+b)/2
  have hac : a ≤ c := by unfold c; linarith
  have hcb : c ≤ b := by unfold c; linarith
  have h₁ : EqOn (bump a b) (fun t => t-a) (uIcc a c) := by
    rw [uIcc_of_le hac]
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    unfold c at ht₂
    exact (max_eq_left (le_min (by linarith : 0 ≤ t-a) (by linarith : 0 ≤ b-t))).trans
      (min_eq_left (by linarith))
  have h₂ : EqOn (bump a b) (fun t => b-t) (uIcc c b) := by
    rw [uIcc_of_le hcb]
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    unfold c at ht₁
    exact (max_eq_left (le_min (by linarith : 0 ≤ t-a) (by linarith : 0 ≤ b-t))).trans
      (min_eq_right (by linarith))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((bump_cont a b).intervalIntegrable a c) ((bump_cont a b).intervalIntegrable c b),
    intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂]
  have hl (x : ℝ) : HasDerivAt (fun t : ℝ => (t-a)^2/2) (x-a) x := by
    convert (((hasDerivAt_id' x).sub_const a).pow 2).div_const (2:ℝ) using 1
    norm_num
  have hr (x : ℝ) : HasDerivAt (fun t : ℝ => -(t-b)^2/2) (b-x) x := by
    convert (((hasDerivAt_id' x).sub_const b).pow 2).neg.div_const (2:ℝ) using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hl x)
      ((continuous_id'.sub continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hr x)
      ((continuous_const.sub continuous_id').intervalIntegrable _ _)]
  unfold c
  ring

private theorem norm_pos {a b : ℝ} (hab : a < b) : 0 < ∫ t, bump a b t := by
  rw [bump_int hab]
  have := sub_pos.mpr hab
  positivity

def cutoff (a b t : ℝ) := (∫ s in a..t, bump a b s) / (∫ s, bump a b s)

private theorem cutoff_diff (a b t : ℝ) :
    HasDerivAt (cutoff a b) (bump a b t / (∫ s, bump a b s)) t :=
  (intervalIntegral.integral_hasDerivAt_right ((bump_cont a b).intervalIntegrable a t)
    (bump_cont a b).stronglyMeasurable.stronglyMeasurableAtFilter
    (bump_cont a b).continuousAt).div_const _

theorem cutoff_contDiff (a b : ℝ) : ContDiff ℝ 1 (cutoff a b) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (cutoff_diff a b t).differentiableAt,?_⟩
  rw [funext (fun t => (cutoff_diff a b t).deriv)]
  exact (bump_cont a b).div_const _

variable {a b t : ℝ}

theorem cutoff_zero (ht : t ≤ a) : cutoff a b t = 0 := by
  have he : EqOn (bump a b) (fun _ => (0:ℝ)) (uIcc a t) := by
    rw [uIcc_of_ge ht]
    exact fun s hs => bump_zero (fun h => h.1.not_ge hs.2)
  rw [cutoff,intervalIntegral.integral_congr he]
  simp

theorem cutoff_one (hab : a < b) (ht : b ≤ t) : cutoff a b t = 1 := by
  have hs : Function.support (bump a b) ⊆ Ioc a t := by
    intro s h
    have hh : s ∈ Ioo a b := by_contra fun h' => h (bump_zero h')
    exact ⟨hh.1,hh.2.le.trans ht⟩
  rw [cutoff,intervalIntegral.integral_eq_integral_of_support_subset hs,div_self (norm_pos hab).ne']

theorem cutoff_deriv_nonneg (hab : a < b) (t : ℝ) : 0 ≤ deriv (cutoff a b) t := by
  rw [(cutoff_diff a b t).deriv]
  exact div_nonneg (bump_nonneg a b t) (norm_pos hab).le

theorem cutoff_deriv_pos (ht : t ∈ Ioo a b) : 0 < deriv (cutoff a b) t := by
  rw [(cutoff_diff a b t).deriv]
  exact div_pos (bump_pos ht) (norm_pos (ht.1.trans ht.2))

theorem cutoff_deriv_zero (ht : t ∉ Ioo a b) : deriv (cutoff a b) t = 0 := by
  rw [(cutoff_diff a b t).deriv,bump_zero ht,zero_div]

theorem cutoff_deriv_le (hab : a < b) (t : ℝ) : deriv (cutoff a b) t ≤ 2/(b-a) := by
  rw [(cutoff_diff a b t).deriv,bump_int hab]
  have hb := sub_pos.mpr hab
  have hh : bump a b t ≤ (b-a)/2 := by
    unfold bump
    rcases le_total (t-a) (b-t) with h|h
    · rw [min_eq_left h]; exact max_le (by linarith) (by linarith)
    · rw [min_eq_right h]; exact max_le (by linarith) (by linarith)
  field_simp
  linarith

theorem cutoff_deriv_compact (a b : ℝ) : HasCompactSupport (deriv (cutoff a b)) :=
  HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun _ ht =>
    cutoff_deriv_zero (fun h => ht (Ioo_subset_Icc_self h))

theorem integral_cutoff_deriv (hab : a < b) : (∫ t, deriv (cutoff a b) t) = 1 := by
  rw [funext (fun t => (cutoff_diff a b t).deriv),integral_div,div_self (norm_pos hab).ne']

theorem cutoff_mono (hab : a < b) : Monotone (cutoff a b) :=
  monotone_of_deriv_nonneg ((cutoff_contDiff a b).differentiable one_ne_zero)
    (cutoff_deriv_nonneg hab)

theorem cutoff_nonneg (hab : a < b) (t : ℝ) : 0 ≤ cutoff a b t := by
  rcases le_total t a with h|h
  · exact (cutoff_zero h).ge
  · exact (cutoff_zero le_rfl).ge.trans (cutoff_mono hab h)

theorem cutoff_le_one (hab : a < b) (t : ℝ) : cutoff a b t ≤ 1 := by
  rcases le_total b t with h|h
  · exact (cutoff_one hab h).le
  · exact (cutoff_mono hab h).trans (cutoff_one hab le_rfl).le

end Strichartz.Slice
