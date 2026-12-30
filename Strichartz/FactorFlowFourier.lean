module

public import Strichartz.FactorInput
import all Strichartz.FactorInput
public import Strichartz.FactorFlowIntegral
import all Strichartz.FactorFlowIntegral
public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup
public import Strichartz.ProductContinuity
import all Strichartz.ProductContinuity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Plancherel factorization by density of pairs of Schwartz functions -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace FourierTransform SchwartzMap
namespace Strichartz.Free
open ProductL2

set_option maxHeartbeats 800000 in
theorem schwartz_factor (g : 𝓢(Plane₂,ℂ)) (v : 𝓢(ℝ,ℂ)) :
    fourier (separatedInput (g.toLp 2 volume) (v.toLp 2 volume)) =
    separatedInput (DimFlow.fourier Plane₂ (g.toLp 2 volume)) (DimFlow.fourier ℝ (v.toLp 2 volume)) := by
  have h₁ : ⇑(separatedInput (g.toLp 2 volume) (v.toLp 2 volume)) =ᵐ[volume]
      prodFn (⇑g) (⇑v) :=
    Filter.EventuallyEq.trans (factor_ae _ _)
      (prodFn_congr (g.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume) (v.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume))
  have h₂ := forward_fourier_ae _ h₁ (prodFn_int g.integrable v.integrable)
  rw [fourier_prodFn] at h₂
  apply Lp.ext
  exact h₂.trans ((Filter.EventuallyEq.trans (factor_ae _ _)
    (prodFn_congr (schwartz_forward g) (schwartz_forward v))).symm)

set_option maxHeartbeats 800000 in
theorem fourier_factor (g : PlaneH) (v : LineH) :
    fourier (separatedInput g v) =
      separatedInput (DimFlow.fourier Plane₂ g) (DimFlow.fourier ℝ v) := by
  have hg : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane₂)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hv : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have ha : Continuous (fun z : PlaneH × LineH => fourier (separatedInput z.1 z.2)) :=
    fourier.continuous.comp continuous_factor
  have hb : Continuous (fun z : PlaneH × LineH =>
      separatedInput (DimFlow.fourier Plane₂ z.1) (DimFlow.fourier ℝ z.2)) :=
    continuous_factor.comp (((DimFlow.fourier Plane₂).continuous.comp continuous_fst).prodMk
      ((DimFlow.fourier ℝ).continuous.comp continuous_snd))
  exact congrFun ((hg.prodMap hv).equalizer ha hb (funext fun z =>
    schwartz_factor z.1 z.2)) (g,v)

end Strichartz.Free
