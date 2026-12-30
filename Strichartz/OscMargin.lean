module

public import Strichartz.Projection
import all Strichartz.Projection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An exact scalar margin on the high-overlap interval. A secant for the
cube bounds its positive root from below, and a secant for
the quadratic bounds the projected mass from above. -/
namespace Strichartz.Projection

theorem improved_margin {W r : ℝ} (hw : 1 ≤ W) (hu : W ≤ 25/21) (hr : r^3 = W) :
    upper W (16/21) 1 < 999999/1000000*r*C := by
  have hr₁ : 1 ≤ r := by
    by_contra! h
    have hq : 0 < r^2 + r + 1 := by linarith only [sq_nonneg (r+1/2)]
    linarith only [mul_pos (sub_pos.mpr h) hq,hr,hw]
  have hr₂ : r ≤ 53/50 := by
    by_contra! h
    have hp : (53/50:ℝ)^3 < r^3 :=
      pow_lt_pow_left₀ h (by norm_num) (by decide)
    linarith only [hp,hr,hu]
  have hc : W-1 ≤ ((53/50)^2 + 53/50 + 1)*(r-1) := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hr₂))
      (show 0 ≤ r+53/50+1 by linarith only [hr₁])
    linarith only [h,hr]
  have hq := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)
  unfold upper coeff C A β
  linarith only [hc,hq,hu]

end Strichartz.Projection
