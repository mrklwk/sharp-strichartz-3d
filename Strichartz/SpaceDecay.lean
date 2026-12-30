module

public import Strichartz.Propagator
import all Strichartz.Propagator
public import Strichartz.TTData
import all Strichartz.TTData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The dispersive constant at the interpolation exponent -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.SpaceKernel

theorem dpos {r : ℝ} (hr : r ≠ 0) : 0 < dispersive r := by
  unfold dispersive
  positivity

theorem decay {r : ℝ} (hr : r ≠ 0) :
    dispersive r ^ (2/5:ℝ) ≤ |r|^(-(3/5):ℝ) := by
  have hp : 0 < π := pi_pos
  have h : π / |4 * π ^ 2 * r| ≤ |r|⁻¹ := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*π^2)]
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : π ≤ 4*π^2 := by nlinarith [two_le_pi]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (abs_nonneg r)
  unfold dispersive
  rw [← Real.rpow_mul (by positivity),show (3/2:ℝ)*(2/5)=3/5 by norm_num,
    Real.rpow_neg (abs_nonneg _),← Real.inv_rpow (abs_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

end Strichartz.Free.SpaceKernel
