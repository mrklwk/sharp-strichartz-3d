module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A cubic upper bound for the real Gaussian directional derivative.
The negative real half-plane requires no higher-order remainder. -/
noncomputable section
namespace Strichartz.LineVariation

private theorem root_cube {u : ℝ} (hu : 0 ≤ u) :
    (u ^ (1/3:ℝ))^3 = u := by
  simpa using Real.rpow_inv_natCast_pow (n:=3) hu (by decide)

private theorem root_square {u : ℝ} (hu : 0 ≤ u) :
    (u ^ (1/3:ℝ))^2 = u ^ (2/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hu]
  norm_num

/-- Concavity at the positive real axis, proved by a polynomial identity. -/
theorem real_axis {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*(u^2+v)^(2/3:ℝ) ≤ (u^(1/3:ℝ))^7 + 2/3*u^(1/3:ℝ)*v := by
  let a := u^(1/3:ℝ)
  let b := (u^2+v)^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have hb : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have h₁ : a^3 = u := root_cube hu
  have h₂ : b^3 = u^2+v := root_cube (by positivity)
  have h₃ : b^2 = (u^2+v)^(2/3:ℝ) := root_square (by positivity)
  rw [← h₁] at h₂
  change u*(u^2+v)^(2/3:ℝ) ≤ a^7+2/3*a*v
  rw [← h₃]
  conv_lhs => rw [← h₁]
  have he : a^7 + 2/3*a*(b^3-(a^3)^2)-a^3*b^2 =
      a/3*(b-a^2)^2*(2*b+a^2) := by ring
  rw [show v = b^3-(a^3)^2 by linarith only [h₂]]
  apply sub_nonneg.mp
  rw [he]
  positivity

/-- The one-variable Taylor polynomial has a nonnegative factored error. -/
theorem seventh_bound {a : ℝ} (ha : 0 ≤ a) :
    a^7 ≤ 1+7/3*(a^3-1)+14/9*(a^3-1)^2+14/81*(a^3-1)^3 := by
  have h : 0 ≤ (a-1)^4*(14*a^5+56*a^4+59*a^3+40*a^2+16*a+4) := by
    positivity
  nlinarith only [h]

/-- The signed cubic estimate on the half-plane where the derivative is positive. -/
theorem signed_cubic {x y : ℝ} (hx : -1 ≤ x) :
    (1+x)*((1+x)^2+y^2)^(2/3:ℝ) ≤
      1+7/3*x+14/9*x^2+2/3*y^2+14/81*x^3+2/9*x*y^2 := by
  let a := (1+x)^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hc : a^3 = 1+x := root_cube (by linarith)
  have ht := seventh_bound ha
  have hl : a ≤ 1+x/3 := by
    have h : 0 ≤ (a-1)^2*(a+2) := by positivity
    nlinarith only [h,hc]
  have hu := real_axis (show 0 ≤ 1+x by linarith) (sq_nonneg y)
  change (1+x)*((1+x)^2+y^2)^(2/3:ℝ) ≤ a^7+2/3*a*y^2 at hu
  rw [hc] at ht
  nlinarith only [hu,ht,mul_le_mul_of_nonneg_right hl (sq_nonneg y)]

/-- Maximizing the signed cubic on a circle uses only its coordinate bounds. -/
theorem cubic_bound {x y r : ℝ} (hr : 0 ≤ r) (hx : x ≤ r)
    (he : x^2+y^2 = r^2) :
    14/81*x^3+2/9*x*y^2 ≤ 14/81*r^3 := by
  have h₁ : 0 ≤ r-x := sub_nonneg.mpr hx
  have h₂ : 0 ≤ 14*r^2-4*r*x-4*x^2 := by
    nlinarith only [sq_nonneg y,sq_nonneg r,he,mul_le_mul_of_nonneg_left hx hr]
  have h₃ := mul_nonneg h₁ h₂
  have h₄ := congrArg (fun v : ℝ => x*v) he
  nlinarith only [h₃,h₄]

/-- Global bound. The quadratic is positive when the real part is negative,
so the bound has a cubic remainder and no fractional higher-order term. -/
theorem derivative_bound (w : ℂ) :
    (1+w.re)*‖1+w‖^(4/3:ℝ) ≤
      1+7/3*w.re+14/9*w.re^2+2/3*w.im^2+14/81*‖w‖^3 := by
  have hn : ‖1+w‖^(4/3:ℝ) = ((1+w.re)^2+w.im^2)^(2/3:ℝ) := by
    have hs : ‖1+w‖^2 = (1+w.re)^2+w.im^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply,pow_two]
    rw [← hs,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have he : w.re^2+w.im^2 = ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,pow_two]
  by_cases hx : -1 ≤ w.re
  · rw [hn]
    exact (signed_cubic hx).trans (by
      linarith only [cubic_bound (norm_nonneg w) (Complex.re_le_norm w) he])
  have hleft : (1+w.re)*‖1+w‖^(4/3:ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  have hq : 0 ≤ 1+7/3*w.re+14/9*w.re^2 := by
    nlinarith only [sq_nonneg (4*w.re+3)]
  linarith only [hleft,hq,sq_nonneg w.im,pow_nonneg (norm_nonneg w) 3]

/-- Form adapted to Gaussian averaging, separating the complex second moment. -/
theorem derivative_covariance (w : ℂ) :
    (1+w.re)*‖1+w‖^(4/3:ℝ) ≤
      1+7/3*w.re+10/9*‖w‖^2+4/9*(w^2).re+14/81*‖w‖^3 := by
  have h := derivative_bound w
  have he : 14/9*w.re^2+2/3*w.im^2 = 10/9*‖w‖^2+4/9*(w^2).re := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,pow_two,Complex.mul_re]
    ring
  linarith only [h,he]

/-- Scaling the previous estimate gives precisely the quadratic term
and the cubic error used before averaging in time. -/
theorem scaled_derivative {s : ℝ} (hs : 0 ≤ s) (Y : ℂ) :
    (1+((↑(Real.sqrt s):ℂ)*Y).re)*‖1+↑(Real.sqrt s)*Y‖^(4/3:ℝ) ≤
      1+Real.sqrt s*(7/3*Y.re)+s*(10/9*‖Y‖^2+4/9*(Y^2).re)+
        14/81*s*Real.sqrt s*‖Y‖^3 := by
  have h := derivative_covariance ((↑(Real.sqrt s):ℂ)*Y)
  have hn : ‖(↑(Real.sqrt s):ℂ)*Y‖ = Real.sqrt s*‖Y‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hr : ((↑(Real.sqrt s):ℂ)*Y).re = Real.sqrt s*Y.re := by simp
  have hq : (((↑(Real.sqrt s):ℂ)*Y)^2).re = s*(Y^2).re := by
    rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt hs]
    simp
  rw [hn,hr,hq] at h
  have he : (Real.sqrt s*‖Y‖)^2 = s*‖Y‖^2 := by rw [mul_pow,Real.sq_sqrt hs]
  have hc : (Real.sqrt s*‖Y‖)^3 = s*Real.sqrt s*‖Y‖^3 := by
    rw [mul_pow,show (Real.sqrt s)^3 = (Real.sqrt s)^2*Real.sqrt s by ring,Real.sq_sqrt hs]
  rw [he,hc] at h
  rw [hr]
  linarith only [h]

end Strichartz.LineVariation
