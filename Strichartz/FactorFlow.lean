module

public import Strichartz.SmoothAngleCoords
import all Strichartz.SmoothAngleCoords
public import Strichartz.LensInverse
import all Strichartz.LensInverse
public import Strichartz.FactorFlowFourier
import all Strichartz.FactorFlowFourier
public import Strichartz.FactorFlowSlices
import all Strichartz.FactorFlowSlices

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Free evolution of arbitrary separated L² initial data -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

theorem phase_factor (t : ℝ) (ξ : R3) :
    phase t ξ = DimFlow.phase t ξ.ofLp.1 * DimFlow.phase t ξ.ofLp.2 := by
  unfold phase DimFlow.phase
  rw [← Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst ξ = ξ.ofLp.1 from rfl, show WithLp.snd ξ = ξ.ofLp.2 from rfl]
  push_cast
  ring

theorem mult_factor (t : ℝ) (g : PlaneH) (v : LineH) :
    mult t (separatedInput g v) = separatedInput (DimFlow.mult t g) (DimFlow.mult t v) := by
  apply Lp.ext
  have he := prodFn_congr (DimFlow.mult_ae t g) (DimFlow.mult_ae t v)
  filter_upwards [mult_ae t (separatedInput g v),factor_ae g v,
    factor_ae (DimFlow.mult t g) (DimFlow.mult t v),he] with ξ h₁ h₂ h₃ h₄
  unfold prodFn at h₄
  rw [h₁,h₂,h₃,h₄,phase_factor]
  ring

theorem flow_factor (t : ℝ) (g : PlaneH) (v : LineH) :
    flow t (separatedInput g v) = separatedInput (planeFlow t g) (lineFlow t v) := by
  apply fourier.injective
  rw [flow,fourier.apply_symm_apply,fourier_factor,mult_factor,fourier_factor]
  simp only [planeFlow,lineFlow,DimFlow.flow,LinearIsometryEquiv.apply_symm_apply]

theorem flow_factor_coord (t : ℝ) (g : PlaneH) (v : LineH) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (separatedInput g v) (t,x) =
        planeFlow t g (WithLp.toLp 2 x.1) * lineFlow t v x.2 := by
  filter_upwards [U_slice t (separatedInput g v),coord_volume.quasiMeasurePreserving.ae
    (factor_ae (planeFlow t g) (lineFlow t v))] with x h₁ h₂
  rw [flow_factor] at h₁
  exact h₁.trans h₂

theorem flow_factor_rep (t : ℝ) (g : PlaneH) (v : LineH) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (separatedInput g v) (t,x) = planeRep g (t,x.1)*lineRep v (t,x.2) := by
  have hf := flow_factor_coord t g v
  rw [Measure.volume_eq_prod] at hf ⊢
  filter_upwards [hf, Measure.quasiMeasurePreserving_fst.ae (planeRep_slice g t),
    Measure.quasiMeasurePreserving_snd.ae (lineRep_slice v t)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
end Strichartz.Free
