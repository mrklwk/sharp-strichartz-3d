module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import all Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
import all Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.MeasureTheory.Integral.Prod

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Fourier transform of an integrable function after pushing forward -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace SchwartzMap FourierTransform
namespace Strichartz.Free.Collision
variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {J : X → E}

def wave (J : X → E) (f : Lp ℂ 2 μ) (y : E) :=
  ∫ x, Complex.exp (↑(-2*π*⟪J x,y⟫_ℝ) * Complex.I) * f x ∂μ

omit [FiniteDimensional ℝ E] in
theorem wave_continuous (h : Measurable J) {f : Lp ℂ 2 μ} (hi : Integrable (⇑f) μ) :
    Continuous (wave J f) := by
  unfold wave
  refine continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hi.norm ?_
  · intro y
    apply Measurable.aestronglyMeasurable
    have hm := (Lp.stronglyMeasurable f).measurable
    fun_prop
  · exact fun y => ae_of_all _ fun x => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · filter_upwards with x
    fun_prop

theorem wave_test [SigmaFinite μ] (h : Measurable J) {f : Lp ℂ 2 μ} (hi : Integrable (⇑f) μ)
    (φ : 𝓢(E,ℂ)) :
    (∫ y, φ y * wave J f y) = ∫ x, (𝓕 φ) (J x) * f x ∂μ := by
  let H := fun (y : E) (x : X) =>
    φ y * (Complex.exp (↑(-2*π*⟪J x,y⟫_ℝ) * Complex.I) * f x)
  have hh : Integrable (Function.uncurry H) (volume.prod μ) := by
    apply (φ.integrable.norm.mul_prod hi.norm).mono'
    · apply Measurable.aestronglyMeasurable
      have hm := (Lp.stronglyMeasurable f).measurable
      have ht := φ.continuous.measurable
      unfold Function.uncurry H
      fun_prop
    · filter_upwards with z
      simp only [Function.uncurry,H,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  refine Eq.trans (b := ∫ y, ∫ x, H y x ∂μ) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with y
    unfold H wave
    exact (integral_const_mul (μ := μ) (φ y)
      (fun x => Complex.exp (↑(-2*π*⟪J x,y⟫_ℝ) * Complex.I) * f x)).symm
  rw [integral_integral_swap hh]
  apply integral_congr_ae
  filter_upwards with x
  unfold H
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  refine Eq.trans ?_ (integral_mul_const (μ := volume) (f x)
    (fun y => Complex.exp (↑(-2*π*⟪y,J x⟫_ℝ) * Complex.I) • φ y))
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_comm (J x) y, smul_eq_mul]
  ring

theorem wave_ae [SigmaFinite μ] (h : Measurable J) {f : Lp ℂ 2 μ} (hi : Integrable (⇑f) μ)
    (v : Lp ℂ 2 (volume : Measure E))
    (hs : ∀ φ : 𝓢(E,ℂ), (∫ x, (𝓕 φ) (J x) * f x ∂μ) = ∫ y, (𝓕 φ) y * v y) :
    wave J f =ᵐ[volume] ⇑(Lp.fourierTransformₗᵢ E ℂ v) := by
  apply ae_eq_of_integral_contDiff_smul_eq (wave_continuous h hi).locallyIntegrable
    ((Lp.memLp (Lp.fourierTransformₗᵢ E ℂ v)).locallyIntegrable (by norm_num))
  intro g hd hg
  let φ : 𝓢(E, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • wave J f x) = ∫ x, φ x • (Lp.fourierTransformₗᵢ E ℂ v) x
  rw [← Lp.toTemperedDistribution_apply]
  change _ = Lp.toTemperedDistribution (𝓕 v : Lp (α := E) ℂ 2 volume) φ
  rw [← Lp.fourier_toTemperedDistribution_eq v,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  simpa only [smul_eq_mul] using (wave_test h hi φ).trans (hs φ)

end Strichartz.Free.Collision
