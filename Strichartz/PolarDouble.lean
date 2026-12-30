module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Doubling the parameter of a periodic integral -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem double_period {g : ℝ → E} (hp : Function.Periodic g (2*π)) (a : ℝ) :
    (∫ x in a..a+2*π+2*π, g x) = (2:ℝ) • ∫ x in a..a+2*π, g x := by
  have hπ : 0 < 2*π := by positivity
  by_cases hi : IntervalIntegrable g volume a (a+2*π)
  · rw [← intervalIntegral.integral_add_adjacent_intervals hi
        (hp.intervalIntegrable_iff.mp hi),hp.intervalIntegral_add_eq (a+2*π) a,two_smul]
  · have hn : ¬ IntervalIntegrable g volume a (a+2*π+2*π) := by
      intro h
      refine hi (h.mono_set ?_)
      rw [uIcc_of_le (by linarith : a ≤ a+2*π),
        uIcc_of_le (by linarith : a ≤ a+2*π+2*π)]
      exact Icc_subset_Icc le_rfl (by linarith)
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hn,smul_zero]

theorem double_shift {g : ℝ → E} (hp : Function.Periodic g (2*π)) (d : ℝ) :
    (∫ θ in Ioc (-(π/2)) (π/2+π), g (2*θ+d)) =
      ∫ θ in Ioc (-(π/2)) (π/2+π), g θ := by
  have hπ := pi_pos
  have h₀ : -(π/2) ≤ π/2+π := by linarith
  rw [← intervalIntegral.integral_of_le h₀,← intervalIntegral.integral_of_le h₀,
    show π/2+π = -(π/2)+2*π by ring,
    intervalIntegral.integral_comp_mul_add g (by norm_num : (2:ℝ) ≠ 0),
    show 2*(-(π/2)+2*π)+d = 2*(-(π/2))+d+2*π+2*π by ring,
    double_period hp,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact hp.intervalIntegral_add_eq _ _

end Strichartz.Free.Polar
