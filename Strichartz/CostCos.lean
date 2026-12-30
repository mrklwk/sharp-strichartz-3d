module

public import Strichartz.SharpGaussSpectrumCos
import all Strichartz.SharpGaussSpectrumCos
public import Mathlib.Tactic.LinearCombination
import all Mathlib.Tactic.LinearCombination

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
/-! The radial majorant at variance 3/4. Integration by parts gives
the three-term recurrence. We cross-multiply throughout. -/
noncomputable section
open Real MeasureTheory
namespace Strichartz.Cost.Radial

def y (t : ℝ) := (cos t+3)/4
def J (k : ℕ) := π⁻¹ * ∫ t in (0:ℝ)..π, y t ^ k

theorem J_zero : J 0 = 1 := by simp [J,pi_ne_zero]

theorem J_one : J 1 = 3/4 := by
  simp only [J,pow_one,y]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (continuous_cos.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
  simp
  field_simp

theorem J_nn (k : ℕ) : 0 ≤ J k := by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg pi_pos.le
  intro t _
  exact pow_nonneg (by unfold y; linarith [neg_one_le_cos t]) _

theorem step (k : ℕ) :
    4*((k:ℝ)+2)*J (k+2) - 3*(2*(k:ℝ)+3)*J (k+1) + 2*((k:ℝ)+1)*J k = 0 := by
  let f (t : ℝ) := sin t * y t ^ (k+1)
  let g (t : ℝ) := 4*((k:ℝ)+2)*y t^(k+2) -
    3*(2*(k:ℝ)+3)*y t^(k+1) + 2*((k:ℝ)+1)*y t^k
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hh := (Real.hasDerivAt_sin t).mul
      ((((Real.hasDerivAt_cos t).add_const 3).div_const 4).pow (k+1))
    convert hh using 1
    · funext x
      simp [f,y]
    · simp only [g,y,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      linear_combination (((k:ℝ)+1)*((cos t+3)/4)^k/4) * Real.sin_sq_add_cos_sq t
  have ht : (∫ t in (0:ℝ)..π, g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold g y; fun_prop) _ _)]
    simp [f]
  unfold g at ht
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by unfold y; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold y; fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by unfold y; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold y; fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ht
  unfold J
  linarith only [congrArg (fun x : ℝ => π⁻¹*x) ht]

end Strichartz.Cost.Radial
