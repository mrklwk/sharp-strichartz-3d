module

public import Strichartz.LineTaylor
import all Strichartz.LineTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import all Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A quantitative bound for the three-halves norm by mean and variance. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.LineVariation

private theorem root_coefficient {a b : ℝ} (ha : 87/100 ≤ a) (hb : 1 ≤ b) :
    a+b/2 ≤ 21/50*(a+b)^2 := by
  have hu : 0 ≤ a-87/100 := by linarith
  have hv : 0 ≤ b-1 := by linarith
  nlinarith only [sq_nonneg (a-87/100),sq_nonneg (b-1),mul_nonneg hu hv,hu,hv]

theorem three_halves_remainder {t m : ℝ} (ht : 19/25 ≤ t) (hm : 1 ≤ m) :
    t*√t ≤ m*√m+3/2*√m*(t-m)+21/50*(t-m)^2 := by
  have ht₀ : 0 ≤ t := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have ha : 87/100 ≤ √t := by
    apply (Real.le_sqrt (by norm_num) ht₀).mpr
    linarith only [ht]
  have hb : 1 ≤ √m := by
    apply (Real.le_sqrt (by norm_num) hm₀).mpr
    simpa using hm
  have h := mul_le_mul_of_nonneg_right (root_coefficient ha hb) (sq_nonneg (√t-√m))
  have he : (√t-√m)^2*(√t+√m)^2 = (t-m)^2 := by
    calc
      _ = ((√t)^2-(√m)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht₀,Real.sq_sqrt hm₀]
  have hf : (√t-√m)^2*(√t+√m/2) = t*√t-m*√m-3/2*√m*(t-m) := by
    calc
      _ = (√t)^2*√t-(√m)^2*√m-3/2*√m*((√t)^2-(√m)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt ht₀,Real.sq_sqrt hm₀]
  nlinarith only [h,he,hf]

theorem two_thirds_mean {j m v : ℝ} (hj : 0 ≤ j) (hm : 1 ≤ m) (hv : 0 ≤ v)
    (h : j ≤ m*√m+21/50*v) : j^(2/3:ℝ) ≤ m+7/25*v := by
  let a := j^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hj _
  have h₁ : a^3 = j := by simpa [a] using Real.rpow_inv_natCast_pow (n:=3) hj (by decide)
  have h₂ : a^2 = j^(2/3:ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hj]
    norm_num
  have hm₀ : 0 ≤ m := by linarith
  have hb : 1 ≤ √m := by
    apply (Real.le_sqrt (by norm_num) hm₀).mpr
    simpa using hm
  rw [← h₂]
  by_cases hle : a^2 ≤ m
  · linarith only [hle,hv]
  have hid : 0 ≤ (a-√m)^2*(2*a+√m) := by positivity
  have he : (√m)^3 = m*√m := by rw [pow_succ,Real.sq_sqrt hm₀]
  have ht : √m*(a^2-m) ≤ 7/25*v := by
    nlinarith only [hid,h₁,Real.sq_sqrt hm₀,he,h]
  nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ a^2-m by linarith)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The integrability assumptions concern only the first two moments.
The fractional moment is derived by domination. -/
theorem variance_norm {X : Ω → ℝ} (hX : Integrable X μ)
    (hX₂ : Integrable (fun t => (X t)^2) μ)
    (hx : ∀ᵐ t ∂μ, 19/25 ≤ X t) (hm : 1 ≤ ∫ t, X t ∂μ) :
    (∫ t, X t*√(X t) ∂μ)^(2/3:ℝ) ≤
      (∫ t, X t ∂μ)+7/25*(∫ t, (X t-(∫ s, X s ∂μ))^2 ∂μ) := by
  let m := ∫ t, X t ∂μ
  have hm₀ : 0 ≤ m := by dsimp [m]; linarith
  have hy : Integrable (fun t => X t*√(X t)) μ := by
    refine ((integrable_const (1:ℝ)).add hX₂).mono'
      (hX.aestronglyMeasurable.mul (continuous_sqrt.comp_aestronglyMeasurable hX.aestronglyMeasurable)) ?_
    filter_upwards [hx] with t ht
    have ht₀ : 0 ≤ X t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg ht₀ (sqrt_nonneg _))]
    change X t*√(X t) ≤ 1+(X t)^2
    by_cases he : X t ≤ 1
    · have hs : √(X t) ≤ 1 := (Real.sqrt_le_one).mpr he
      nlinarith only [ht₀,he,mul_le_mul_of_nonneg_left hs ht₀,sq_nonneg (X t)]
    have hs : √(X t) ≤ X t := by
      apply (Real.sqrt_le_left ht₀).mpr
      nlinarith only [he]
    nlinarith only [mul_le_mul_of_nonneg_left hs ht₀]
  have hv : Integrable (fun t => (X t-m)^2) μ := by
    have he : (fun t => (X t-m)^2) = (fun t => (X t)^2-2*m*X t+m^2) := by
      funext t
      ring
    rw [he]
    exact (hX₂.sub (hX.const_mul _)).add (integrable_const _)
  have hr := integral_mono_ae hy
    (((integrable_const (m*√m)).add ((hX.sub (integrable_const m)).const_mul (3/2*√m))).add
      (hv.const_mul (21/50))) (hx.mono fun t ht => three_halves_remainder ht hm)
  have he : (∫ t, m*√m+3/2*√m*(X t-m)+21/50*(X t-m)^2 ∂μ) =
      m*√m+21/50*(∫ t, (X t-m)^2 ∂μ) := by
    have hc := integrable_const (μ:=μ) (m*√m)
    have hl : Integrable (fun t => 3/2*√m*(X t-m)) μ :=
      (hX.sub (integrable_const m)).const_mul (3/2*√m)
    have he₁ := integral_add (hc.add hl) (hv.const_mul (21/50))
    have he₂ := integral_add hc hl
    simp only [Pi.add_apply] at he₁ he₂
    rw [he₁,he₂,integral_const_mul,integral_const_mul,integral_sub hX (integrable_const m)]
    simp [m,integral_const_mul]
  exact two_thirds_mean (integral_nonneg_of_ae (hx.mono fun t ht =>
    mul_nonneg (by linarith) (sqrt_nonneg _))) hm
    (integral_nonneg fun t => sq_nonneg _) (by simpa only [Pi.add_apply,Pi.sub_apply,he] using hr)

end Strichartz.LineVariation
