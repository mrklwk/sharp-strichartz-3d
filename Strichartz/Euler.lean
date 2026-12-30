module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import all Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import all Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalities
import all Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import all Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Testing the maximizing equation

For the exponent 10/3, a supporting linear inequality suffices to derive
the Euler equation from the extremal inequality along a real line.
Only a scalar function is differentiated, after taking the integral.
-/

namespace Strichartz

open MeasureTheory

/-- A supporting linear inequality at a complex value. Young's inequality
avoids differentiating the absolute value at zero. -/
theorem euler_support (a b : ℂ) (r : ℝ) :
    ‖a‖ ^ (10/3 : ℝ) + 10/3*r * (‖a‖ ^ (4/3 : ℝ) * (star a * b).re)
      ≤ ‖a + r • b‖ ^ (10/3 : ℝ) := by
  have h : ‖a‖^2 + r * (star a * b).re ≤ ‖a‖ * ‖a + r • b‖ := by
    have hc := Complex.re_le_norm (star a * (a + r • b))
    rw [norm_mul, norm_star, mul_add, mul_smul_comm, Complex.add_re,
      Complex.smul_re, smul_eq_mul, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re] at hc
    exact hc
  have hlin := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg a) (4/3 : ℝ))
  have hpq : Real.HolderConjugate (10/3) (10/7) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hy := Real.young_inequality_of_nonneg (norm_nonneg (a + r • b))
    (Real.rpow_nonneg (norm_nonneg a) (7/3 : ℝ)) hpq
  have ha : ‖a‖ ^ (10/3 : ℝ) = ‖a‖ ^ (4/3 : ℝ) * ‖a‖^2 := by
    rw [← Real.rpow_add_natCast' (norm_nonneg a) (by norm_num : (4/3 : ℝ) + ↑(2 : ℕ) ≠ 0)]
    norm_num
  have hb : ‖a‖ ^ (7/3 : ℝ) = ‖a‖ ^ (4/3 : ℝ) * ‖a‖ := by
    rw [← Real.rpow_add_one' (norm_nonneg a) (by norm_num : (4/3 : ℝ) + 1 ≠ 0)]
    norm_num
  rw [← Real.rpow_mul (norm_nonneg a), show (7/3 : ℝ)*(10/7) = 10/3 by norm_num,
    ha, hb] at hy
  rw [ha]
  linarith only [hlin, hy]

/-- An affine minorant touching the scalar extremal bound at zero has
the same slope there. -/
theorem euler_slope {K W I : ℝ}
    (h : ∀ r : ℝ, K + 10/3*r*I ≤ K * (1 + 2*r + r^2*W) ^ (5/3 : ℝ)) :
    I = K := by
  let F := fun r : ℝ => K * (1 + 2*r + r^2*W) ^ (5/3 : ℝ) - (K + 10/3*r*I)
  have hm : IsMinOn F Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro r
    have hzero : F 0 = 0 := by simp [F]
    rw [hzero]
    exact sub_nonneg.mpr (h r)
  have hmin : IsLocalMin F 0 := hm.isLocalMin Filter.univ_mem
  have hid := hasDerivAt_id' (0 : ℝ)
  have hq : HasDerivAt (fun r : ℝ => 1 + 2*r + r^2*W) 2 0 := by
    have haux := ((hid.const_mul 2).const_add 1).add ((hid.pow 2).mul_const W)
    norm_num at haux
    exact haux
  have hpow := hq.rpow_const (Or.inr (by norm_num : (1:ℝ) ≤ 5/3))
  have hder := (hpow.const_mul K).sub (((hid.const_mul (10/3)).mul_const I).const_add K)
  have heq := hmin.hasDerivAt_eq_zero hder
  norm_num at heq
  linarith only [heq]

/-- The test function `g` is scaled so its real input pairing with the
unit maximizer is one. `W` denotes its squared input norm. -/
theorem euler_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} {K W : ℝ}
    (hint : ∀ r : ℝ, Integrable (fun x => ‖f x + r • g x‖ ^ (10/3 : ℝ)) μ)
    (hlin : Integrable (fun x => ‖f x‖ ^ (4/3 : ℝ) * (star (f x) * g x).re) μ)
    (hmass : (∫ x, ‖f x‖ ^ (10/3 : ℝ) ∂μ) = K)
    (hmax : ∀ r : ℝ, (∫ x, ‖f x + r • g x‖ ^ (10/3 : ℝ) ∂μ) ≤
      K * (1 + 2*r + r^2*W) ^ (5/3 : ℝ)) :
    (∫ x, ‖f x‖ ^ (4/3 : ℝ) * (star (f x) * g x).re ∂μ) = K := by
  have hf : Integrable (fun x => ‖f x‖ ^ (10/3 : ℝ)) μ := by simpa using hint 0
  apply euler_slope (W := W)
  intro r
  have hlo := hlin.const_mul (10/3*r)
  have he := integral_mono (hf.add hlo) (hint r) (fun x => euler_support (f x) (g x) r)
  simp only [Pi.add_apply, integral_add hf hlo, integral_const_mul, hmass] at he
  exact he.trans (hmax r)

/-- Recover measurability of a real pairing from three norms, even when no
representatives for the two complex functions have been chosen measurably. -/
private theorem polarize_variation (a b : ℂ) :
    ‖a‖ ^ (4/3 : ℝ) * (star a * b).re =
      (‖a + (0 : ℝ) • b‖ ^ (10/3 : ℝ)) ^ (2/5 : ℝ) *
        (((‖a + (1 : ℝ) • b‖ ^ (10/3 : ℝ)) ^ (3/5 : ℝ) -
          (‖a + (-1 : ℝ) • b‖ ^ (10/3 : ℝ)) ^ (3/5 : ℝ)) / 4) := by
  have hs (w : ℂ) : (‖w‖ ^ (10/3 : ℝ)) ^ (3/5 : ℝ) = Complex.normSq w := by
    rw [← Real.rpow_mul (norm_nonneg w), show (10/3 : ℝ) * (3/5) = 2 by norm_num,
      Real.rpow_two, Complex.normSq_eq_norm_sq]
  simp only [hs, Complex.real_smul, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [
    ← Real.rpow_mul (norm_nonneg a), show (10/3 : ℝ) * (2/5) = 4/3 by norm_num,
    add_comm a b, Complex.normSq_add, Complex.normSq_sub, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Integrability of the linear term follows from the three power integrals
for variations with parameters zero and plus or minus one. -/
theorem euler_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ}
    (hint : ∀ r : ℝ, Integrable (fun x => ‖f x + r • g x‖ ^ (10/3 : ℝ)) μ) :
    Integrable (fun x => ‖f x‖ ^ (4/3 : ℝ) * (star (f x) * g x).re) μ := by
  have hm : AEStronglyMeasurable
      (fun x => ‖f x‖ ^ (4/3 : ℝ) * (star (f x) * g x).re) μ := by
    simp only [polarize_variation]
    exact (( (hint 0).aemeasurable.pow_const (2/5 : ℝ)).mul
      ((((hint 1).aemeasurable.pow_const (3/5 : ℝ)).sub
        ((hint (-1)).aemeasurable.pow_const (3/5 : ℝ))).div_const 4)).aestronglyMeasurable
  refine integrable_of_le_of_le hm ?_ ?_
    (((hint 0).sub (hint (-1))).const_mul (3/10))
    (((hint 1).sub (hint 0)).const_mul (3/10))
  · refine ae_of_all μ fun x => ?_
    have hlo := euler_support (f x) (g x) (-1)
    simp only [Pi.sub_apply, Complex.real_smul, Complex.ofReal_zero, zero_mul, add_zero] at hlo ⊢
    linarith only [hlo]
  · refine ae_of_all μ fun x => ?_
    have hhi := euler_support (f x) (g x) 1
    simp only [Pi.sub_apply, Complex.real_smul, Complex.ofReal_zero, zero_mul, add_zero] at hhi ⊢
    linarith only [hhi]

/-- The maximizing equation follows from the power-integral hypotheses alone. -/
theorem euler_of_extremality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} {K W : ℝ}
    (hint : ∀ r : ℝ, Integrable (fun x => ‖f x + r • g x‖ ^ (10/3 : ℝ)) μ)
    (hmass : (∫ x, ‖f x‖ ^ (10/3 : ℝ) ∂μ) = K)
    (hmax : ∀ r : ℝ, (∫ x, ‖f x + r • g x‖ ^ (10/3 : ℝ) ∂μ) ≤
      K * (1 + 2*r + r^2*W) ^ (5/3 : ℝ)) :
    (∫ x, ‖f x‖ ^ (4/3 : ℝ) * (star (f x) * g x).re ∂μ) = K :=
  euler_test hint (euler_integrable hint) hmass hmax

end Strichartz
