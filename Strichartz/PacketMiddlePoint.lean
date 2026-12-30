module

public import Strichartz.SharpGaussIntegral
import all Strichartz.SharpGaussIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A purely quadratic majorant in the middle range

Write x = Re(1+z) and y = |1+z|^(2/3). Completing the square in x
leaves a quintic in y. A second square leaves only positive coefficients.
The identity holds even when 1+z = 0.
-/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem middle_real (x y : ℝ) (hy : 0 ≤ y) :
    x*y^2 ≤ 43/1000*y^5 + 979/1000 +
      (2284/1000*(x-1) + 49/100*(2*(x-1)^2 - (y^3-2*x+1))) + (y^3-2*x+1) := by
  have hp : 0 ≤ 675*(490*x-250*y^2-174)^2 +
      (31605*y+10558)*(15*y^2-47*y+31)^2 +
      19935*y^3 + 230408*y^2 + 393607*y + 11837 := by positivity
  linarith only [hp]

theorem middle_point : Majorant (43/1000) (979/1000) (2284/1000) (49/100) 0 1 0 := by
  intro z
  let x := (1+z).re
  let y := ‖1+z‖^(2/3:ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have h₂ : ‖1+z‖^(4/3:ℝ) = y^2 := by
    unfold y
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have h₅ : ‖1+z‖^(10/3:ℝ) = y^5 := by
    unfold y
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have h₃ : y^3 = ‖1+z‖^2 := by
    unfold y
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have hz : z.re = x-1 := by simp [x]
  have hs : (z^2).re = 2*(x-1)^2 - ‖z‖^2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re]
    ring
  have hn : ‖z‖^2 = y^3-2*x+1 := by
    rw [h₃]
    simp only [x, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [h₂,h₅,hz,hs,hn]
  simpa only [zero_mul,sub_zero,add_zero,mul_one] using middle_real x y hy

end Strichartz.Free.Gauss
