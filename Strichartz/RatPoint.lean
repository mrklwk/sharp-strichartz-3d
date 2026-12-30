module

public import Strichartz.SharpGaussIntegral
import all Strichartz.SharpGaussIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Completing the square leaves a quintic with two double
roots, at 9/10 and 9/4, and a negative simple root. -/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem square_real (x y : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ y^3-2*x+1) :
    x*y^2 ≤ 4267/100000*y^5 + 9767/10000 +
      (397241/173600*(x-1) + 49/100*(2*(x-1)^2 - (y^3-2*x+1))) + (y^3-2*x+1) := by
  have hp : 0 ≤ 49/50*(x-25/49*(y^2+3429/4960))^2 +
      250/5859*(y-9/10)^2*(y-9/4)^2*(y+9/28) := by positivity
  linarith only [hp,hz,pow_nonneg hy 5]

theorem square_point : Majorant (4267/100000) (9767/10000) (397241/173600) (49/100) 0 1 0 := by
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
  simpa only [zero_mul,sub_zero,add_zero,mul_one] using square_real x y hy (hn ▸ sq_nonneg ‖z‖)

end Strichartz.Free.Gauss
