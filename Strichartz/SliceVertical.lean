module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all Mathlib.MeasureTheory.Integral.IntegralEqImproper

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The variation estimate on a line

Integrating the derivative on either side of a point gives two copies
of the value at that point. The two half-lines are complementary, so
the sum of the two variations is the full variation. -/

noncomputable section
open MeasureTheory Set
namespace Strichartz.Slice

variable {f : ℝ → ℝ}

theorem twice_abs_le_variation (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : ℝ) :
    2 * |f x| ≤ ∫ t, |deriv f t| := by
  have hi : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hl : |∫ t in Iic x, deriv f t| ≤ ∫ t in Iic x, |deriv f t| :=
    abs_integral_le_integral_abs
  have hr : |∫ t in Ioi x, deriv f t| ≤ ∫ t in Ioi x, |deriv f t| :=
    abs_integral_le_integral_abs
  rw [hc.integral_Iic_deriv_eq hf] at hl
  rw [hc.integral_Ioi_deriv_eq hf,abs_neg] at hr
  rw [two_mul,← integral_add_compl (measurableSet_Iic (a:=x)) hi.abs,compl_Iic]
  exact add_le_add hl hr

theorem twice_le_variation (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : ℝ) :
    2 * f x ≤ ∫ t, |deriv f t| :=
  (mul_le_mul_of_nonneg_left (le_abs_self (f x)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (twice_abs_le_variation hf hc x)

theorem vertical (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hn : ∀ t, 0 ≤ f t) :
    2 * (∫ t, f t ^ 2) ≤ (∫ t, f t) * (∫ t, |deriv f t|) := by
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hs : Integrable (fun t => f t ^ 2) := by
    simp only [sq]
    exact (hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right
  rw [← integral_const_mul,← integral_mul_const]
  refine integral_mono (hs.const_mul 2) (hi.mul_const _) (fun x => ?_)
  change 2 * f x ^ 2 ≤ f x * _
  rw [sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (twice_le_variation hf hc x) (hn x)

end Strichartz.Slice
