module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The interval step for the compact multiplier estimate.
It bounds every real parameter from adjacent sampled inequalities. -/
namespace Strichartz.MultiplierInterpolation

/-- The exact defect in linear interpolation of the cube. -/
theorem cubic_defect (a h t : ℝ) :
    (1-t)*a^3+t*(a+h)^3-(a+t*h)^3 = t*(1-t)*h^2*(3*a+(1+t)*h) := by ring

/-- The cubic interpolation error on an interval of length h. -/
theorem cubic_error {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*a^3+t*(a+h)^3-(a+t*h)^3 ≤ 3*(a+h)*h^2/4 := by
  rw [cubic_defect]
  have h₁ : 0 ≤ t*(1-t) := mul_nonneg ht (sub_nonneg.mpr ht')
  have h₂ : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (2*t-1)]
  have h₃ : 3*a+(1+t)*h ≤ 3*(a+h) := by nlinarith
  calc
    _ ≤ t*(1-t)*h^2*(3*(a+h)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ (1/4)*h^2*(3*(a+h)) := by
      have hp := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ h^2*(3*(a+h)) by positivity)
      nlinarith only [hp]
    _ = _ := by ring

/-- Endpoint inequalities with an explicit safety margin imply the
inequality throughout the interval. No differentiability is required. -/
theorem interval_bound {a h t c d e : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₀ : c*a^2 ≤ d*(a^3-3*(a+h)*h^2/4)+e)
    (h₁ : c*(a+h)^2 ≤ d*((a+h)^3-3*(a+2*h)*h^2/4)+e) :
    c*(a+t*h)^2 ≤ d*(a+t*h)^3+e := by
  have hs : (a+t*h)^2 ≤ (1-t)*a^2+t*(a+h)^2 := by
    nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg h)]
  have hi := cubic_error ha hh ht ht'
  have hb₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht')
  have hb₁ := mul_le_mul_of_nonneg_left h₁ ht
  have hm := mul_nonneg (mul_nonneg (mul_nonneg hd ht) hh) (sq_nonneg h)
  have hi' := mul_le_mul_of_nonneg_left hi hd
  have hs' := mul_le_mul_of_nonneg_left hs hc
  nlinarith only [hb₀,hb₁,hm,hi',hs']

end Strichartz.MultiplierInterpolation
