module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import all Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Pointwise representative of the inverse Plancherel transform
Test the L² identity against compactly supported smooth functions, then
use the classical inverse Fourier integral. This avoids having to establish
Schwartz seminorm bounds for complex Gaussians.
-/
noncomputable section
open MeasureTheory Real
open scoped SchwartzMap TemperedDistribution FourierTransform
namespace Strichartz.Free

theorem inverse_fourier_ae (f : H) {v : R3 → ℂ}
    (he : ⇑f =ᵐ[volume] v) (hi : Integrable v) :
    ⇑(fourier.symm f) =ᵐ[volume] 𝓕⁻ v := by
  have hL : Continuous (fun p : R3 × R3 => (-innerₗ R3) p.1 p.2) := continuous_inner.neg
  have hc : Continuous (𝓕⁻ v) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar hL hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourier.symm f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let φ : 𝓢(R3, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • (𝓕⁻ f) x) = ∫ x, φ x • (𝓕⁻ v) x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  refine Eq.trans (b := ∫ x, (𝓕⁻ φ) x • v x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · have hf : (-innerₗ R3).flip = -innerₗ R3 := by
      ext x y
      change -inner ℝ y x = -inner ℝ x y
      rw [real_inner_comm]
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ R3) (μ := volume)
      continuous_fourierChar hL φ.integrable hi
    rw [hf] at h
    simp only [SchwartzMap.fourierInv_coe]
    exact h

theorem dim_R3 : Module.finrank ℝ R3 = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (Plane₂ × ℝ)).finrank_eq,Module.finrank_prod,
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

def packet (b : ℂ) (ξ : R3) := Complex.exp (-b * (↑‖ξ‖ : ℂ)^2)

theorem packet_integrable {b : ℂ} (hb : 0 < b.re) : Integrable (packet b) := by
  apply (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : R3)).congr
  exact Filter.Eventually.of_forall fun ξ => by simp only [packet,zero_mul,add_zero]

theorem packet_mem {b : ℂ} (hb : 0 < b.re) : MemLp (packet b) 2 volume := by
  have hm : Continuous (packet b) := by unfold packet; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (packet_integrable (b := b+b) (by simp; linarith)).norm.congr ?_
  filter_upwards with ξ
  rw [← norm_pow,packet,packet,sq (Complex.exp _),← Complex.exp_add]
  congr 2
  ring

def amplitude (b : ℂ) := ((π : ℂ) / b)^((↑(3/2:ℝ)):ℂ)

theorem packet_inverse {b : ℂ} (hb : 0 < b.re) (x : R3) :
    𝓕⁻ (packet b) x = amplitude b * Complex.exp (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2 / b) := by
  rw [fourierInv_eq_fourier_neg]
  unfold packet amplitude
  rw [fourier_gaussian_innerProductSpace hb,dim_R3,norm_neg]
  push_cast
  rfl

/-!
# Exact Gaussian evolution for the 3D Fourier group
The Fourier-side width is 2π²(1+2it). Keeping a quotient of amplitudes
avoids a choice of branch when manipulating the 3/2 power.
-/

def width (t : ℝ) : ℂ := ↑(2*π^2:ℝ)*(1+↑(2*t)*Complex.I)

theorem width_pos (t : ℝ) : 0 < (width t).re := by
  rw [show (width t).re = 2*π^2 by simp [width,pow_two]]
  positivity

theorem width_ne (t : ℝ) : width t ≠ 0 := by
  intro h
  have := width_pos t
  rw [h,Complex.zero_re] at this
  exact lt_irrefl _ this

theorem amplitude_ne (t : ℝ) : amplitude (width t) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')
    (width_ne t)))

def initial : H := (packet_mem (width_pos 0)).toLp (packet (width 0))
def factor : ℂ := ↑(π ^ (-3/4:ℝ)) / amplitude (width 0)
def gaussian : H := factor • fourier.symm initial

theorem initial_ae : ⇑initial =ᵐ[volume] packet (width 0) := MemLp.coeFn_toLp _

theorem mult_initial (t : ℝ) : ⇑(mult t initial) =ᵐ[volume] packet (width t) := by
  filter_upwards [mult_ae t initial,initial_ae] with ξ ha hb
  rw [ha,hb,phase,packet,packet,← Complex.exp_add]
  congr 1
  unfold width
  push_cast
  ring

theorem gaussian_flow (t : ℝ) :
    ⇑(flow t gaussian) =ᵐ[volume] fun x : R3 =>
      factor * amplitude (width t) * Complex.exp (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2 / width t) := by
  have hm : mult t (factor • initial) = factor • mult t initial := by
    simpa using mult_linear factor 0 t initial initial
  rw [flow,gaussian,map_smul,LinearIsometryEquiv.apply_symm_apply,hm,map_smul]
  filter_upwards [Lp.coeFn_smul factor (fourier.symm (mult t initial)),
    inverse_fourier_ae _ (mult_initial t) (packet_integrable (width_pos t))] with x ha hb
  rw [ha,Pi.smul_apply,smul_eq_mul,hb,packet_inverse (width_pos t),mul_assoc]

theorem gaussian_ae : ⇑gaussian =ᵐ[volume] fun x : R3 =>
    ((π ^ (-3/4:ℝ) * exp (-‖x‖^2/2) : ℝ) : ℂ) := by
  have h := gaussian_flow 0
  rw [flow_zero] at h
  filter_upwards [h] with x hx
  rw [hx,factor,div_mul_cancel₀ _ (amplitude_ne 0),Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  simp [width]
  field_simp

/-!
# Modulus of the evolved Gaussian
-/

theorem width_sq (t : ℝ) : Complex.normSq (width t) =
    (2*π^2)^2 * (1+4*t^2) := by
  rw [width,map_mul,Complex.normSq_ofReal,← Complex.ofReal_one,Complex.normSq_add_mul_I]
  ring

theorem width_norm (t : ℝ) : ‖width t‖ = 2*π^2 * √(1+4*t^2) := by
  rw [Complex.norm_def,width_sq,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

theorem exponent_real (t : ℝ) (x : R3) :
    (-(π:ℂ)^2 * (↑‖x‖ : ℂ)^2 / width t).re = -‖x‖^2/(2*(1+4*t^2)) := by
  rw [Complex.div_re,width_sq]
  simp [width,pow_two]
  have hp := pi_pos
  field_simp

theorem factor_mul_amplitude_norm (t : ℝ) :
    ‖factor‖ * ‖amplitude (width t)‖ = π^(-3/4:ℝ)*(1+4*t^2)^(-3/4:ℝ) := by
  have hp := pi_pos
  have hh : 0 < 1+4*t^2 := by positivity
  rw [factor,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    mul_div_assoc]
  congr 1
  unfold amplitude
  rw [Complex.norm_cpow_real,Complex.norm_cpow_real,← Real.div_rpow (norm_nonneg _)
    (norm_nonneg _),norm_div,norm_div,width_norm,width_norm]
  have he : ‖(π:ℂ)‖/(2*π^2*√(1+4*t^2)) / (‖(π:ℂ)‖/(2*π^2*√(1+4*(0:ℝ)^2))) =
      (√(1+4*t^2))⁻¹ := by
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    norm_num
    field_simp
  rw [he,Real.inv_rpow (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,
    ← Real.rpow_neg hh.le]
  norm_num

theorem gaussian_flow_norm (t : ℝ) :
    ∀ᵐ x : R3 ∂volume, ‖flow t gaussian x‖ =
      π ^ (-3/4:ℝ) * (1+4*t^2)^(-3/4:ℝ) * exp (-‖x‖^2/(2*(1+4*t^2))) := by
  filter_upwards [gaussian_flow t] with x hx
  rw [hx,norm_mul,norm_mul,factor_mul_amplitude_norm,Complex.norm_exp,exponent_real]

end Strichartz.Free
