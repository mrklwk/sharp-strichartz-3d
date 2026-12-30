module

public import Strichartz.GroundMoment29
import all Strichartz.GroundMoment29
public import Strichartz.LineScalarBarrier
import all Strichartz.LineScalarBarrier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Assembly of the positive source estimate from the quadratic moments
and the cubic error. The bound uses no fractional higher-order remainder. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.LineVariation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lp_three_halves {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hn : ∀ t, 0 ≤ f t) :
    lpNorm f (ENNReal.ofReal (3/2:ℝ)) μ = (∫ t, (f t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hf]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2),
    Real.norm_of_nonneg (hn _), show (3/2:ℝ)⁻¹=2/3 by norm_num]

/-- Positive-part domination and Minkowski, with integrability derived. -/
theorem positive_source_norm {Q B K : Ω → ℝ} {c : ℝ}
    (hQ : AEStronglyMeasurable Q μ)
    (hB : MemLp B (ENNReal.ofReal (3/2:ℝ)) μ)
    (hK : MemLp K (ENNReal.ofReal (3/2:ℝ)) μ)
    (hBn : ∀ t, 0 ≤ B t) (hKn : ∀ t, 0 ≤ K t) (hc : 0 ≤ c)
    (hb : ∀ t, Q t ≤ B t+c*K t) :
    MemLp (fun t => max (Q t) 0) (ENNReal.ofReal (3/2:ℝ)) μ ∧
    (∫ t, (max (Q t) 0)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      (∫ t, (B t)^(3/2:ℝ) ∂μ)^(2/3:ℝ)+
        c*(∫ t, (K t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) := by
  have hmajor : MemLp (fun t => B t+c*K t) (ENNReal.ofReal (3/2:ℝ)) μ :=
    hB.add (hK.const_mul c)
  have hmeas : AEStronglyMeasurable (fun t => max (Q t) 0) μ :=
    (hQ.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hbound (t : Ω) : ‖max (Q t) 0‖ ≤ B t+c*K t := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (hb t) (add_nonneg (hBn t) (mul_nonneg hc (hKn t)))
  have hi := hmajor.mono' hmeas (.of_forall hbound)
  refine ⟨hi, ?_⟩
  have hsmul : lpNorm (fun t => c*K t) (ENNReal.ofReal (3/2:ℝ)) μ =
      c*lpNorm K (ENNReal.ofReal (3/2:ℝ)) μ := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm,
      Real.norm_of_nonneg hc] using lpNorm_const_smul (p:=ENNReal.ofReal (3/2:ℝ)) c K μ
  have hadd := lpNorm_add_le hB (g:=fun t => c*K t) (by norm_num)
  change lpNorm (fun t => B t+c*K t) _ _ ≤ _ at hadd
  have h := (lpNorm_mono_real hmajor hbound).trans hadd
  rw [hsmul, lp_three_halves hmeas (fun t => le_max_right _ _),
    lp_three_halves hB.aestronglyMeasurable hBn,
    lp_three_halves hK.aestronglyMeasurable hKn] at h
  exact h

/-- Assembly of the mean, variance, and cubic estimates. This is the
source bound needed after identifying the actual Gaussian coordinates. -/
theorem source_from_mean_variance [IsProbabilityMeasure μ]
    {Q B K : Ω → ℝ} {M v s : ℝ}
    (hQ : AEStronglyMeasurable Q μ) (hB : Integrable B μ)
    (hB₂ : Integrable (fun t => (B t)^2) μ)
    (hx : ∀ t, 19/25 ≤ B t)
    (hK : AEStronglyMeasurable K μ) (hKn : ∀ t, 0 ≤ K t)
    (hKi : Integrable (fun t => (K t)^(3/2:ℝ)) μ)
    (hKb : (∫ t, (K t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 9/10)
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hmean : M ≤ 9/25-19/500*v^2) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : (∫ t, B t ∂μ) = 1+10/9*s*M)
    (hvar : (∫ t, (B t-(∫ z, B z ∂μ))^2 ∂μ) ≤
      s*(229/1000*v+Real.sqrt s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)))^2)
    (hsource : ∀ t, Q t ≤ B t+(14/81*s*Real.sqrt s)*K t) :
    MemLp (fun t => max (Q t) 0) (ENNReal.ofReal (3/2:ℝ)) μ ∧
    (∫ t, (max (Q t) 0)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤
      1+s*(2/5+97/500*s+39/250*Real.sqrt s) := by
  have hBn (t : Ω) : 0 ≤ B t := le_trans (by norm_num) (hx t)
  have hBm₂ : MemLp B (ENNReal.ofReal (2:ℝ)) μ := by
    apply (integrable_norm_rpow_iff hB.aestronglyMeasurable (by norm_num) (by finiteness)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2),
      Real.norm_of_nonneg (hBn _), Real.rpow_two] using hB₂
  have hBm : MemLp B (ENNReal.ofReal (3/2:ℝ)) μ := hBm₂.mono_exponent (by norm_num)
  have hKm : MemLp K (ENNReal.ofReal (3/2:ℝ)) μ := by
    apply (integrable_norm_rpow_iff hK (by norm_num) (by finiteness)).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/2),
      Real.norm_of_nonneg (hKn _)] using hKi
  have hc : 0 ≤ 14/81*s*Real.sqrt s := by positivity
  obtain ⟨hi, hb⟩ := positive_source_norm hQ hBm hKm hBn hKn hc hsource
  refine ⟨hi, ?_⟩
  have hpow (t : Ω) : (B t)^(3/2:ℝ)=B t*Real.sqrt (B t) := by
    calc
      _ = (B t)^(1+(1/2:ℝ)) := by norm_num
      _ = (B t)^1*(B t)^(1/2:ℝ) :=
        Real.rpow_add_of_nonneg (hBn t) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hquad : (∫ t, (B t)^(3/2:ℝ) ∂μ)^(2/3:ℝ) ≤ 1+s*(2/5+97/500*s) := by
    simpa only [hpow] using quadratic_average hB hB₂ (.of_forall hx)
      hM hv hv' hmean hs hs' he hvar
  have hsmall := mul_le_mul_of_nonneg_left hKb hc
  have hsr : 0 ≤ s*Real.sqrt s := by positivity
  nlinarith only [hb, hquad, hsmall, hsr]

/-- The cubic-only source bound is stronger than the existing barrier. -/
theorem cubic_bound_le_barrier {s : ℝ} (hs : 0 ≤ s) :
    1+s*(2/5+97/500*s+39/250*Real.sqrt s) ≤ Strichartz.Free.LineScalar.R s := by
  unfold Strichartz.Free.LineScalar.R
  have h : 0 ≤ s*s^(2/3:ℝ) := mul_nonneg hs (Real.rpow_nonneg hs _)
  nlinarith only [h]

end Strichartz.LineVariation
