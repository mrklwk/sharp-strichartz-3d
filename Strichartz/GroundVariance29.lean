module

public import Strichartz.GroundAssembly29
import all Strichartz.GroundAssembly29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The variance estimate for the quadratic spatial mean follows from
its three second moments by the L² triangle inequality. -/
noncomputable section
open MeasureTheory
namespace Strichartz.LineVariation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lp_two {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ t, (f t)^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sqrt_eq_rpow, show (2:ℝ)⁻¹=1/2 by norm_num]

theorem memLp_two {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun t => (f t)^2) μ) : MemLp f 2 μ := by
  apply (integrable_norm_rpow_iff hf (by norm_num) (by finiteness)).mp
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi

private theorem lp_mul (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun t => c*f t) 2 μ = c*lpNorm f 2 μ := by
  simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_of_nonneg hc]
    using lpNorm_const_smul (p:=2) c f μ

private theorem square_integrable {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun t => (f t)^2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    using hf.integrable_norm_rpow (by norm_num) (by finiteness)

variable [IsProbabilityMeasure μ]

theorem centered_square_integral {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ t, (f t-(∫ x, f x ∂μ))^2 ∂μ) =
      (∫ t, (f t)^2 ∂μ)-(∫ t, f t ∂μ)^2 := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have hi₂ := square_integrable hf
  let m := ∫ t, f t ∂μ
  have hp (t : Ω) : (f t-m)^2=(f t)^2-2*m*f t+m^2 := by ring
  change (∫ t, (f t-m)^2 ∂μ)=(∫ t, (f t)^2 ∂μ)-m^2
  simp_rw [hp]
  erw [integral_add (hi₂.sub (hi.const_mul (2*m))) (integrable_const (m^2)),
    integral_sub hi₂ (hi.const_mul (2*m))]
  simp only [integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]
  change (∫ t, (f t)^2 ∂μ)-2*m*m+m^2=(∫ t, (f t)^2 ∂μ)-m^2
  ring

/-- The three second moments give the variance expression used in the
source estimate. -/
theorem quadratic_variance {L R C : Ω → ℝ} {s v : ℝ}
    (hL : MemLp L 2 μ) (hR : MemLp R 2 μ) (hC : MemLp C 2 μ)
    (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hL0 : (∫ t, L t ∂μ)=0) (hC0 : (∫ t, C t ∂μ)=0)
    (hL₂ : (∫ t, (L t)^2 ∂μ)≤(229/1000*v)^2)
    (hR₂ : (∫ t, (R t)^2 ∂μ)≤3/10)
    (hC₂ : (∫ t, (C t)^2 ∂μ)≤3/20) :
    let B := fun t => 1+Real.sqrt s*L t+s*(10/9*R t+4/9*C t)
    (∫ t, (B t-(∫ x, B x ∂μ))^2 ∂μ) ≤
      s*(229/1000*v+Real.sqrt s*
        (10/9*Real.sqrt (3/10-(∫ t, R t ∂μ)^2)+4/9*Real.sqrt (3/20)))^2 := by
  let M := ∫ t, R t ∂μ
  let R₀ := fun t => R t-M
  let B := fun t => 1+Real.sqrt s*L t+s*(10/9*R t+4/9*C t)
  let D := fun t => Real.sqrt s*L t+s*(10/9*R₀ t+4/9*C t)
  have hR₀ : MemLp R₀ 2 μ := hR.sub (memLp_const M)
  have hD : MemLp D 2 μ :=
    (hL.const_mul (Real.sqrt s)).add (((hR₀.const_mul (10/9)).add (hC.const_mul (4/9))).const_mul s)
  have hL' : lpNorm L 2 μ ≤ 229/1000*v := by
    rw [lp_two hL.aestronglyMeasurable]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,hL₂⟩
  have hR' : lpNorm R₀ 2 μ ≤ Real.sqrt (3/10-M^2) := by
    rw [lp_two hR₀.aestronglyMeasurable]
    apply Real.sqrt_le_sqrt
    change (∫ t, (R t-(∫ x, R x ∂μ))^2 ∂μ)≤3/10-M^2
    rw [centered_square_integral hR]
    linarith only [hR₂]
  have hC' : lpNorm C 2 μ ≤ Real.sqrt (3/20) := by
    rw [lp_two hC.aestronglyMeasurable]
    exact Real.sqrt_le_sqrt hC₂
  have hnorm : lpNorm D 2 μ ≤ Real.sqrt s*(229/1000*v)+
      s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)) := by
    have hinner := lpNorm_add_le (hR₀.const_mul (10/9))
      (g:=fun t => 4/9*C t) (by norm_num : (1:ENNReal)≤2)
    have houter := lpNorm_add_le (hL.const_mul (Real.sqrt s))
      (g:=fun t => s*(10/9*R₀ t+4/9*C t)) (by norm_num : (1:ENNReal)≤2)
    rw [lp_mul _ (by norm_num),lp_mul _ (by norm_num)] at hinner
    change lpNorm (fun t => 10/9*R₀ t+4/9*C t) 2 μ ≤ _ at hinner
    rw [lp_mul _ (Real.sqrt_nonneg s),lp_mul _ hs] at houter
    change lpNorm D 2 μ ≤ _ at houter
    have hi : lpNorm (fun t => 10/9*R₀ t+4/9*C t) 2 μ ≤
        10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20) := by
      linarith only [hinner,hR',hC']
    nlinarith only [houter,mul_le_mul_of_nonneg_left hi hs,
      mul_le_mul_of_nonneg_left hL' (Real.sqrt_nonneg s)]
  have hmeanB : (∫ t, B t ∂μ)=1+10/9*s*M := by
    have hiL := hL.integrable (by norm_num : (1:ENNReal)≤2)
    have hiR := hR.integrable (by norm_num : (1:ENNReal)≤2)
    have hiC := hC.integrable (by norm_num : (1:ENNReal)≤2)
    dsimp only [B]
    erw [integral_add ((integrable_const (1:ℝ)).add (hiL.const_mul (Real.sqrt s)))
      (((hiR.const_mul (10/9)).add (hiC.const_mul (4/9))).const_mul s),
      integral_add (integrable_const (1:ℝ)) (hiL.const_mul (Real.sqrt s))]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,integral_const_mul,hL0,mul_zero,add_zero]
    erw [integral_add (hiR.const_mul (10/9)) (hiC.const_mul (4/9))]
    simp only [integral_const_mul,hC0,mul_zero,add_zero]
    dsimp only [M]
    ring
  have he (t : Ω) : B t-(∫ x, B x ∂μ)=D t := by
    rw [hmeanB]
    dsimp only [B,D,R₀]
    ring
  change (∫ t, (B t-(∫ x, B x ∂μ))^2 ∂μ) ≤ _
  simp_rw [he]
  have hsq := pow_le_pow_left₀ (lpNorm_nonneg (f:=D) (p:=2) (μ:=μ)) hnorm 2
  rw [lp_two hD.aestronglyMeasurable,Real.sq_sqrt
    (integral_nonneg fun t => sq_nonneg (D t))] at hsq
  have hf : Real.sqrt s*(229/1000*v)+s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)) =
      Real.sqrt s*(229/1000*v+Real.sqrt s*(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20))) := by
    linear_combination -(10/9*Real.sqrt (3/10-M^2)+4/9*Real.sqrt (3/20)) * Real.sq_sqrt hs
  rw [hf,mul_pow,Real.sq_sqrt hs] at hsq
  exact hsq

end Strichartz.LineVariation
