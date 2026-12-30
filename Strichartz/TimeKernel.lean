module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import all Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.MeanInequalities
import all Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import all Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A rescaled integrable majorant for the time convolution

At a point where the density is x, use a kernel of width 1/x and mass
proportional to x. Near the origin its exponent is -3/5. The exponent -2
at infinity matches the complementary weight in Young's inequality.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Time

def profile (r : ℝ) : ℝ :=
  if |r| ≤ 1 then |r| ^ (-(3/5) : ℝ) else |r| ^ (-2 : ℝ)

theorem profile_nonneg (r : ℝ) : 0 ≤ profile r := by
  unfold profile
  split <;> positivity

theorem profile_measurable : Measurable profile := by
  unfold profile
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ ?_ <;> fun_prop

theorem profile_integral : (∫ r, profile r) = 7 := by
  let g (r : ℝ) := if r ≤ 1 then r ^ (-(3/5) : ℝ) else r ^ (-2 : ℝ)
  have hs : Set.EqOn (fun r : ℝ => r ^ (-(3/5):ℝ)) g (Ioc 0 1) := by
    intro r hr
    exact (if_pos hr.2).symm
  have hl : Set.EqOn (fun r : ℝ => r ^ (-2:ℝ)) g (Ioi 1) := by
    intro r hr
    exact (if_neg (not_le.mpr hr)).symm
  have h₁ : IntegrableOn g (Ioc 0 1) := by
    have hi : IntegrableOn (fun r : ℝ => r ^ (-(3/5):ℝ)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    exact hi.congr_fun hs measurableSet_Ioc
  have h₂ : IntegrableOn g (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      zero_lt_one).congr_fun hl measurableSet_Ioi
  change (∫ r, g |r|) = 7
  rw [integral_comp_abs,← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂,
    ← setIntegral_congr_fun measurableSet_Ioc hs,← setIntegral_congr_fun measurableSet_Ioi hl,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num)),
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one,
    Real.zero_rpow (by norm_num : -(3/5:ℝ)+1 ≠ 0)]
  norm_num

theorem profile_integrable : Integrable profile := by
  by_contra h
  have hz := integral_undef h
  rw [profile_integral] at hz
  norm_num at hz

def kernel (x r : ℝ) : ℝ := x^2 * profile (x*r)

theorem kernel_nonneg (x r : ℝ) : 0 ≤ kernel x r :=
  mul_nonneg (sq_nonneg _) (profile_nonneg _)

theorem kernel_integrable (x t : ℝ) : Integrable (fun s => kernel x (t-s)) := by
  by_cases hx : x = 0
  · simp [hx,kernel]
  exact ((profile_integrable.comp_mul_left' hx).comp_sub_left t).const_mul (x^2)

theorem kernel_integral {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (∫ s, kernel x (t-s)) = x * ∫ r, profile r := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,kernel]
  unfold kernel
  rw [integral_const_mul,integral_sub_left_eq_self (fun r => profile (x*r)) volume t,
    Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr h),smul_eq_mul]
  field_simp

theorem kernel_small {x r : ℝ} (hx : 0 < x) (hs : x * |r| ≤ 1) :
    kernel x r = x ^ (7/10:ℝ) * x ^ (7/10:ℝ) * |r| ^ (-(3/5) : ℝ) := by
  rw [kernel,profile,abs_mul,abs_of_pos hx,if_pos hs,mul_rpow hx.le (abs_nonneg _),
    ← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hx,← Real.rpow_add hx]
  norm_num

theorem kernel_large {x r : ℝ} (hx : 0 ≤ x) (hs : 1 < x * |r|) :
    kernel x r = |r| ^ (-2 : ℝ) := by
  have hp : x ≠ 0 := by intro h; norm_num [h] at hs
  rw [kernel,profile,abs_mul,abs_of_nonneg hx,if_neg (not_le.mpr hs),
    mul_rpow hx (abs_nonneg _),← mul_assoc,Real.rpow_neg hx,
    Real.rpow_two,mul_inv_cancel₀ (pow_ne_zero _ hp),one_mul]

private theorem young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) :
    x ^ (7/10:ℝ) * y ^ (7/10:ℝ) * |r| ^ (-(3/5) : ℝ) ≤ x*y + |r| ^ (-2:ℝ) := by
  have hn := Real.rpow_nonneg (abs_nonneg r) (-2:ℝ)
  have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ) ≤ 7/10)
    (by norm_num : (0:ℝ) ≤ 3/10) (mul_nonneg hx hy) hn (by norm_num)
  rw [mul_rpow hx hy,← Real.rpow_mul (abs_nonneg r),
    show (-2:ℝ)*(3/10) = -(3/5) by norm_num] at h
  linarith only [h,mul_nonneg hx hy,hn]

private theorem one_side {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (r : ℝ) :
    x ^ (7/10:ℝ) * y ^ (7/10:ℝ) * |r| ^ (-(3/5) : ℝ) ≤ x*y + kernel x r := by
  have hx := hy.trans hxy
  rcases hx.eq_or_lt with he|hp
  · rw [← he,Real.zero_rpow (by norm_num : (7/10:ℝ) ≠ 0)]
    simpa only [zero_mul,zero_add] using kernel_nonneg 0 r
  rcases le_or_gt (x*|r|) 1 with hs|hs
  · rw [kernel_small hp hs]
    refine le_add_of_nonneg_of_le (mul_nonneg hx hy) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy hxy (by norm_num)) (by positivity)) (by positivity)
  · rw [kernel_large hx hs]
    exact young hx hy r

theorem pointwise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t s : ℝ) :
    x ^ (7/10:ℝ) * y ^ (7/10:ℝ) * |t-s| ^ (-(3/5) : ℝ) ≤
      x*y + kernel x (t-s) + kernel y (s-t) := by
  rcases le_total y x with h|h
  · exact (one_side hy h (t-s)).trans (le_add_of_nonneg_right (kernel_nonneg _ _))
  · have he := one_side hx h (s-t)
    rw [mul_comm (y ^ (7/10:ℝ)),abs_sub_comm s t,mul_comm y x] at he
    linarith only [he,kernel_nonneg x (t-s)]

end Strichartz.Free.Time
