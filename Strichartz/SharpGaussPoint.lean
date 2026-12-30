module

public import Strichartz.SharpGaussPointReal
import all Strichartz.SharpGaussPointReal
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Pointwise majorants for the nearest-Gaussian test

The same real coordinates apply to both rows. They cover z = -1 directly,
since neither the coordinate change nor the proof divides by |1+z|.
-/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem coordinates (z : ℂ) :
    ∃ t x : ℝ, 0 ≤ t ∧ x ≤ t^3 ∧ (1+z).re = x ∧
      ‖1+z‖^(4/3:ℝ) = t^4 ∧ ‖1+z‖^(10/3:ℝ) = t^10 ∧
      z.re = x-1 ∧ (z^2).re = 2*(x-1)^2-‖z‖^2 ∧
      (z^3).re = 4*(x-1)^3-3*(x-1)*‖z‖^2 ∧ ‖z‖^2 = t^6-2*x+1 := by
  let t := ‖1+z‖^(1/3:ℝ)
  let x := (1+z).re
  have ht : t^3 = ‖1+z‖ := by
    unfold t
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  refine ⟨t,x,by unfold t; positivity,ht.symm ▸ Complex.re_le_norm _,rfl,?_,?_,?_,?_,?_,?_⟩
  · unfold t
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  · unfold t
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  · simp [x]
  · rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [x,pow_two,Complex.add_re,Complex.one_re,Complex.mul_re]
    ring
  · rw [Complex.sq_norm,Complex.normSq_apply,show z^3 = z^2*z from pow_succ z 2]
    simp only [x,Complex.add_re,Complex.one_re,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  · rw [show (6:ℕ) = 3*2 from rfl,pow_mul,ht]
    simp only [x,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    ring

theorem point_first (z : ℂ) :
    (1+z).re * ‖1+z‖^(4/3:ℝ) ≤
      (9/1000:ℝ)*‖1+z‖^(10/3:ℝ) + 991/1000 +
      ((691/300:ℝ)*z.re + 471/1000*(z^2).re - 55/10000*(z^3).re) +
      ‖z‖^2*(1125/1000 + 9/100*z.re) := by
  obtain ⟨t,x,ht,hx,hX,h₄,h₁₀,h₁,h₂,h₃,hn⟩ := coordinates z
  rw [hX,h₄,h₁₀,h₁,h₂,h₃,hn]
  linarith only [real_first ht hx]

theorem point_second (z : ℂ) :
    (1+z).re * ‖1+z‖^(4/3:ℝ) ≤
      (703/100000:ℝ)*‖1+z‖^(10/3:ℝ) + 104/100 +
      ((24677/10000:ℝ)*z.re + 549/1000*(z^2).re - 1185/100000*(z^3).re) +
      ‖z‖^2*(10806/10000 + 802/10000*z.re) := by
  obtain ⟨t,x,ht,hx,hX,h₄,h₁₀,h₁,h₂,h₃,hn⟩ := coordinates z
  rw [hX,h₄,h₁₀,h₁,h₂,h₃,hn]
  linarith only [real_second ht hx]

end Strichartz.Free.Gauss
