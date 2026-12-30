module

public import Strichartz.GroundAssembly29
import all Strichartz.GroundAssembly29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Spatial integration of the cubic Taylor estimate under a Gaussian
probability law. No differentiability or integrability is left implicit. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

def sourceIntegrand (s : ℝ) (Y : ℂ) : ℝ :=
  (1+((Real.sqrt s:ℂ)*Y).re)*‖1+(Real.sqrt s:ℂ)*Y‖^(4/3:ℝ)

theorem sourceIntegrand_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (Y : ℂ) :
    ‖sourceIntegrand s Y‖ ≤ 5+4*‖Y‖^3 := by
  let w : ℂ := 1+(Real.sqrt s:ℂ)*Y
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  have hsr : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs'
  have hw' : ‖w‖ ≤ 1+‖Y‖ := by
    have h := norm_add_le (1:ℂ) ((Real.sqrt s:ℂ)*Y)
    rw [norm_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hsr (norm_nonneg Y)])
  have hre : ‖sourceIntegrand s Y‖ ≤ ‖w‖^(7/3:ℝ) := by
    unfold sourceIntegrand
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have he : 1+((Real.sqrt s:ℂ)*Y).re=w.re := by simp [w]
    rw [he]
    calc
      _ ≤ ‖w‖*‖w‖^(4/3:ℝ) :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (Real.rpow_nonneg hw _)
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
        rw [← Real.rpow_add_of_nonneg hw (by norm_num) (by norm_num)]
        norm_num
  have hpow : ‖w‖^(7/3:ℝ) ≤ 1+‖w‖^3 := by
    by_cases h : ‖w‖≤1
    · have h' := Real.rpow_le_one hw h (by norm_num : (0:ℝ)≤7/3)
      linarith only [h',pow_nonneg hw 3]
    · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (by norm_num : (7/3:ℝ)≤3)
      norm_num only [Real.rpow_ofNat] at h'
      linarith only [h']
  have hc : (1+‖Y‖)^3 ≤ 4+4*‖Y‖^3 := by
    have h := mul_nonneg (sq_nonneg (‖Y‖-1)) (show 0≤‖Y‖+1 by positivity)
    nlinarith only [h]
  have hwc := pow_le_pow_left₀ hw hw' 3
  linarith only [hre,hpow,hc,hwc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sourceIntegrand_integrable {Y : Ω → ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hY : AEStronglyMeasurable Y μ)
    (h₃ : Integrable (fun x => ‖Y x‖^3) μ) :
    Integrable (fun x => sourceIntegrand s (Y x)) μ := by
  apply ((integrable_const (5:ℝ)).add (h₃.const_mul 4)).mono' ?_
    (.of_forall fun x => sourceIntegrand_bound hs hs' (Y x))
  unfold sourceIntegrand
  have hW : AEStronglyMeasurable (fun x => (1:ℂ)+(Real.sqrt s:ℂ)*Y x) μ :=
    aestronglyMeasurable_const.add (hY.const_mul (Real.sqrt s:ℂ))
  have hRe := Complex.continuous_re.comp_aestronglyMeasurable hW
  have hP := (hW.norm.aemeasurable.pow_const (4/3:ℝ)).aestronglyMeasurable
  convert hRe.mul hP using 1

private theorem real_part_integrable {Y : Ω → ℂ} (hY : AEStronglyMeasurable Y μ)
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ) : Integrable (fun x => (Y x).re) μ := by
  apply ((integrable_const (1:ℝ)).add h₂).mono'
    (Complex.continuous_re.comp_aestronglyMeasurable hY)
  exact .of_forall fun x => (Complex.abs_re_le_norm _).trans (by
    change ‖Y x‖ ≤ 1+‖Y x‖^2
    nlinarith only [sq_nonneg (‖Y x‖-1/2)])

private theorem square_real_integrable {Y : Ω → ℂ} (hY : AEStronglyMeasurable Y μ)
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ) : Integrable (fun x => ((Y x)^2).re) μ := by
  apply h₂.mono' (Complex.continuous_re.comp_aestronglyMeasurable (hY.pow 2))
  exact .of_forall fun x => by
    change |((Y x)^2).re| ≤ ‖Y x‖^2
    have h := Complex.abs_re_le_norm ((Y x)^2)
    rw [norm_pow] at h
    exact h

def spatialQuadratic (μ : Measure Ω) (s : ℝ) (Y : Ω → ℂ) : ℝ :=
  1+Real.sqrt s*(7/3*(∫ x, (Y x).re ∂μ))+
    s*(10/9*(∫ x, ‖Y x‖^2 ∂μ)+4/9*(∫ x, ((Y x)^2).re ∂μ))

/-- Integrating the exact Taylor inequality yields the quadratic mean
and cubic remainder, with every spatial integral justified. -/
theorem spatial_source_bound {Y : Ω → ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hY : AEStronglyMeasurable Y μ)
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ)
    (hp : Integrable (fun x => ‖Y x‖^(10/3:ℝ)) μ) :
    (∫ x, sourceIntegrand s (Y x) ∂μ) ≤ spatialQuadratic μ s Y+
      (14/81*s*Real.sqrt s)*(∫ x, ‖Y x‖^3 ∂μ) := by
  have h₃ := spatial_cubic_integrable h₂ hp
  have hRe := real_part_integrable hY h₂
  have hSq := square_real_integrable hY h₂
  have hl := (hRe.const_mul (7/3)).const_mul (Real.sqrt s)
  have hq := ((h₂.const_mul (10/9)).add (hSq.const_mul (4/9))).const_mul s
  have hc := h₃.const_mul (14/81*s*Real.sqrt s)
  have hconst := integrable_const (μ:=μ) (1:ℝ)
  have h := integral_mono (sourceIntegrand_integrable hs hs' hY h₃)
    (((hconst.add hl).add hq).add hc) (fun x => scaled_derivative hs (Y x))
  change (∫ x, sourceIntegrand s (Y x) ∂μ) ≤
    ∫ x, 1+Real.sqrt s*(7/3*(Y x).re)+s*(10/9*‖Y x‖^2+4/9*((Y x)^2).re)+
      (14/81*s*Real.sqrt s)*‖Y x‖^3 ∂μ at h
  erw [integral_add ((hconst.add hl).add hq) hc,
    integral_add (hconst.add hl) hq, integral_add hconst hl] at h
  simp only [integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  erw [integral_add (h₂.const_mul (10/9)) (hSq.const_mul (4/9))] at h
  simp only [integral_const_mul] at h
  exact h

/-- The quadratic spatial mean is uniformly bounded below on the
entire range s≤1/3, using only the linear-moment bound. -/
theorem spatialQuadratic_lower {Y : Ω → ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) (hY : AEStronglyMeasurable Y μ)
    (h₂ : Integrable (fun x => ‖Y x‖^2) μ)
    (hlin : -(41/100:ℝ) ≤ 7/3*(∫ x, (Y x).re ∂μ)) :
    19/25 ≤ spatialQuadratic μ s Y := by
  have hq (x : Ω) : 0 ≤ 10/9*‖Y x‖^2+4/9*((Y x)^2).re := by
    have hb := (abs_le.mp (Complex.abs_re_le_norm ((Y x)^2))).1
    rw [norm_pow] at hb
    nlinarith only [hb,sq_nonneg ‖Y x‖]
  have hSq := square_real_integrable hY h₂
  have hi : 0 ≤ ∫ x, 10/9*‖Y x‖^2+4/9*((Y x)^2).re ∂μ := integral_nonneg hq
  erw [integral_add (h₂.const_mul (10/9)) (hSq.const_mul (4/9)),
    integral_const_mul, integral_const_mul] at hi
  have hsqrt : Real.sqrt s ≤ 24/41 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith only [hs']
  have hl := mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg s)
  unfold spatialQuadratic
  nlinarith only [hl,hsqrt,mul_nonneg hs hi]

end Strichartz.LineVariation
