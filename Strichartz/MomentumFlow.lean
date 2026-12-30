module

public import Strichartz.MomentumWave
import all Strichartz.MomentumWave
public import Strichartz.UniqueMomentum
import all Strichartz.UniqueMomentum
public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Fourier inversion for the free flow on a dense class -/
noncomputable section
open MeasureTheory Real
open scoped SchwartzMap TemperedDistribution FourierTransform InnerProductSpace
namespace Strichartz.Free.Collision
open DimFlow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def good (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Set (Input E) :=
  {f | Integrable (⇑(DimFlow.fourier E f))}

theorem dense_good : Dense (good E) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have h := (DimFlow.fourier E).symm.surjective.denseRange.comp hd
    (DimFlow.fourier E).symm.continuous
  refine Dense.mono ?_ h
  rintro _ ⟨φ,rfl⟩
  change Integrable (⇑(DimFlow.fourier E ((DimFlow.fourier E).symm (φ.toLp 2 volume))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact φ.integrable.congr (φ.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume).symm

theorem inverse_fourier_ae (f : Input E) {v : E → ℂ}
    (he : ⇑f =ᵐ[volume] v) (hi : Integrable v) :
    ⇑((DimFlow.fourier E).symm f) =ᵐ[volume] 𝓕⁻ v := by
  have hL : Continuous (fun p : E × E => (-innerₗ E) p.1 p.2) := continuous_inner.neg
  have hc : Continuous (𝓕⁻ v) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar hL hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((DimFlow.fourier E).symm f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let φ : 𝓢(E, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • (𝓕⁻ f) x) = ∫ x, φ x • (𝓕⁻ v) x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  refine Eq.trans (b := ∫ x, (𝓕⁻ φ) x • v x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · have hf : (-innerₗ E).flip = -innerₗ E := by
      ext x y
      change -inner ℝ y x = -inner ℝ x y
      rw [real_inner_comm]
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E) (μ := volume)
      continuous_fourierChar hL φ.integrable hi
    rw [hf] at h
    simp only [SchwartzMap.fourierInv_coe]
    exact h

theorem flow_wave {f : Input E} (hf : f ∈ good E) (t : ℝ) :
    ∀ᵐ x ∂volume, DimFlow.flow t f x =
      wave momentum (DimFlow.fourier E f) (WithLp.toLp 2 (-x,-t)) := by
  let p := DimFlow.fourier E f
  have hm : Continuous (DimFlow.phase t : E → ℂ) := by unfold DimFlow.phase; fun_prop
  have hi : Integrable (fun ξ => DimFlow.phase t ξ * p ξ) := by
    apply (show Integrable (⇑p) volume from hf).norm.mono'
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p))
    exact ae_of_all _ fun ξ => by simp [DimFlow.unit_phase]
  filter_upwards [inverse_fourier_ae (DimFlow.mult t p) (DimFlow.mult_ae t p) hi] with x hx
  refine hx.trans ?_
  rw [Real.fourierInv_eq',wave]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul,DimFlow.phase,← mul_assoc,← Complex.exp_add,momentum,WithLp.prod_inner_apply]
  change Complex.exp _ * p ξ =
    Complex.exp (↑(-2*π*(inner ℝ ξ (-x)+inner ℝ (-2*π*‖ξ‖^2) (-t)))*Complex.I) * p ξ
  rw [inner_neg_right,show ⟪-2*π*‖ξ‖^2, -t⟫_ℝ = (-t)*(-2*π*‖ξ‖^2) from rfl]
  congr 2
  push_cast
  ring

end Strichartz.Free.Collision
