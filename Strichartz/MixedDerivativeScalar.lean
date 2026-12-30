module

public import Strichartz.Euler
import all Strichartz.Euler
public import Mathlib.Analysis.InnerProductSpace.NormPow
import all Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.ParametricIntegral
import all Mathlib.Analysis.Calculus.ParametricIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar estimates used to differentiate the planar mixed moment.
The bounds are only domination bounds; no sharp constant is changed. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.MixedDerivative

/-- A coarse bound valid for every nonnegative real power. -/
theorem add_rpow_bound {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a+b)^p ≤ 2^p*(a^p+b^p) := by
  rcases le_total a b with h|h
  · calc
      (a+b)^p ≤ (2*b)^p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2^p*b^p := Real.mul_rpow (by norm_num) hb
      _ ≤ 2^p*(a^p+b^p) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc
      (a+b)^p ≤ (2*a)^p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2^p*a^p := Real.mul_rpow (by norm_num) ha
      _ ≤ 2^p*(a^p+b^p) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

def slope (a b : ℂ) : ℝ :=
  (10/3:ℝ)*‖a‖^(4/3:ℝ)*(star a*b).re

theorem affine_deriv (a b : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ‖a+s • b‖^(10/3:ℝ)) (slope (a+r • b) b) r := by
  have h := (hasFDerivAt_norm_rpow (a+r • b) (by norm_num : (1:ℝ)<10/3)).comp_hasDerivAt r
    (((hasDerivAt_id r).smul_const b).const_add a)
  convert h using 1 <;> try rfl
  try simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  norm_num [slope, Complex.inner, RCLike.inner_apply]
  left
  ring

theorem affine_norm_le (a b : ℂ) {r : ℝ} (hr : |r| ≤ 1) :
    ‖a+r • b‖ ≤ ‖a‖+‖b‖ := by
  calc
    ‖a+r • b‖ ≤ ‖a‖+‖r • b‖ := norm_add_le _ _
    _ = ‖a‖+|r| * ‖b‖ := by rw [Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖a‖+‖b‖ := by gcongr; simpa using mul_le_mul_of_nonneg_right hr (norm_nonneg b)

theorem affine_power_le (a b : ℂ) {r : ℝ} (hr : |r| ≤ 1) :
    ‖a+r • b‖^(10/3:ℝ) ≤ (‖a‖+‖b‖)^(10/3:ℝ) :=
  Real.rpow_le_rpow (norm_nonneg _) (affine_norm_le a b hr) (by norm_num)

theorem slope_bound (a b : ℂ) {r : ℝ} (hr : |r| ≤ 1) :
    ‖slope (a+r • b) b‖ ≤ (10/3:ℝ)*(‖a‖+‖b‖)^(10/3:ℝ) := by
  have hp : |(star (a+r • b)*b).re| ≤ ‖a+r • b‖*‖b‖ := by
    simpa only [norm_mul,norm_star] using Complex.abs_re_le_norm (star (a+r • b)*b)
  have hn := affine_norm_le a b hr
  have hb : ‖b‖ ≤ ‖a‖+‖b‖ := le_add_of_nonneg_left (norm_nonneg _)
  have hq : (‖a‖+‖b‖)^(4/3:ℝ) * ((‖a‖+‖b‖)*(‖a‖+‖b‖)) =
      (‖a‖+‖b‖)^(10/3:ℝ) := by
    rw [← sq,← Real.rpow_add_natCast' (by positivity : 0 ≤ ‖a‖+‖b‖)
      (by norm_num : (4/3:ℝ)+(2:ℕ) ≠ 0)]
    norm_num
  rw [slope,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10/3),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    (10/3:ℝ)*‖a+r • b‖^(4/3:ℝ)*|(star (a+r • b)*b).re|
        ≤ (10/3:ℝ)*(‖a‖+‖b‖)^(4/3:ℝ)*((‖a‖+‖b‖)*(‖a‖+‖b‖)) := by
          apply mul_le_mul
          · gcongr
          · exact hp.trans (mul_le_mul hn hb (norm_nonneg b) (by positivity))
          · exact abs_nonneg _
          · positivity
    _ = (10/3:ℝ)*(‖a‖+‖b‖)^(10/3:ℝ) := by rw [mul_assoc,hq]

end Strichartz.MixedDerivative
