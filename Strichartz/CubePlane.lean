module

public import Strichartz.CubeFourier
import all Strichartz.CubeFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The line tensor square in planar oscillator coordinates -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

namespace Cube

theorem phase_factor (t : ℝ) (ξ : Plane₂) :
    DimFlow.phase t ξ = DimFlow.phase t ξ.ofLp.1 * DimFlow.phase t ξ.ofLp.2 := by
  unfold DimFlow.phase
  rw [← Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst ξ = ξ.ofLp.1 from rfl, show WithLp.snd ξ = ξ.ofLp.2 from rfl]
  push_cast
  ring

theorem mult_factor (t : ℝ) (g v : LineH) :
    DimFlow.mult t (separatedInput g v) =
      separatedInput (DimFlow.mult t g) (DimFlow.mult t v) := by
  apply Lp.ext
  have he := prodFn_congr (DimFlow.mult_ae t g) (DimFlow.mult_ae t v)
  filter_upwards [DimFlow.mult_ae t (separatedInput g v),factor_ae g v,
    factor_ae (DimFlow.mult t g) (DimFlow.mult t v),he] with ξ h₁ h₂ h₃ h₄
  unfold prodFn at h₄
  rw [h₁,h₂,h₃,h₄,phase_factor]
  ring

theorem flow_factor (t : ℝ) (g v : LineH) :
    planeFlow t (separatedInput g v) = separatedInput (lineFlow t g) (lineFlow t v) := by
  apply (DimFlow.fourier Plane₂).injective
  rw [planeFlow,DimFlow.flow,LinearIsometryEquiv.apply_symm_apply,
    fourier_factor,mult_factor,fourier_factor]
  simp only [lineFlow,DimFlow.flow,LinearIsometryEquiv.apply_symm_apply]

theorem flow_factor_rep (t : ℝ) (g v : LineH) :
    ∀ᵐ x ∂(volume : Measure Plane),
      planeRep (separatedInput g v) (t,x) = lineRep g (t,x.1)*lineRep v (t,x.2) := by
  have hf : ∀ᵐ x ∂(volume : Measure Plane),
      planeRep (separatedInput g v) (t,x) = lineFlow t g x.1 * lineFlow t v x.2 := by
    filter_upwards [planeRep_slice (separatedInput g v) t,plane_coord_preserving.quasiMeasurePreserving.ae
      (factor_ae (lineFlow t g) (lineFlow t v))] with x h₁ h₂
    rw [flow_factor] at h₁
    exact h₁.trans h₂
  rw [Measure.volume_eq_prod] at hf ⊢
  filter_upwards [hf, Measure.quasiMeasurePreserving_fst.ae (lineRep_slice g t),
    Measure.quasiMeasurePreserving_snd.ae (lineRep_slice v t)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem first_factor (g v : LineH) {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Plane),
      planeFirst (separatedInput g v) θ x = lineFirst g θ x.1 * lineFirst v θ x.2 := by
  letI := haar_plane
  have hc := cos_pos_of_mem_Ioo hθ
  have ha : (cos θ)⁻¹ = ((cos θ)^(1/2:ℝ))⁻¹ * ((cos θ)^(1/2:ℝ))⁻¹ := by
    rw [← mul_inv,← Real.rpow_add hc,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hc).ne').ae
    (flow_factor_rep (time θ) g v)] with x hx
  have he : Complex.exp (↑((2*θ-(x.1^2+x.2^2)*tan θ)/2:ℝ) * Complex.I) =
      Complex.exp (↑((θ-x.1^2*tan θ)/2:ℝ)*Complex.I) *
      Complex.exp (↑((θ-x.2^2*tan θ)/2:ℝ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [planeFirst,lineFirst,lineFirst,he,hx]
  simp only [Prod.smul_fst,Prod.smul_snd]
  rw [show (↑((cos θ)⁻¹):ℂ) =
      ↑(((cos θ)^(1/2:ℝ))⁻¹) * ↑(((cos θ)^(1/2:ℝ))⁻¹) by rw [ha,Complex.ofReal_mul]]
  ring

end Cube

def lineSquare (v : LineH) : PlaneH := Cube.separatedInput v v

theorem lineSquare_norm (v : LineH) : ‖lineSquare v‖ = ‖v‖ * ‖v‖ := Cube.factor_norm v v

theorem lineSquare_osc (v : LineH) :
    ∀ᵐ θ ∂angle, ∀ᵐ x ∂(volume : Measure Plane),
      planeOsc (lineSquare v) θ x = lineOsc v θ x.1 * lineOsc v θ x.2 := by
  letI := haar_plane
  filter_upwards [angle_windows] with θ h
  by_cases hθ : θ ∈ window
  · simpa only [lineSquare,planeOsc,lineOsc,if_pos hθ] using Cube.first_factor v v hθ
  · have he := (Measure.quasiMeasurePreserving_smul volume
      (show (-1:ℝ) ≠ 0 by norm_num)).ae (Cube.first_factor v v (h.resolve_left hθ))
    simpa only [lineSquare,planeOsc,lineOsc,if_neg hθ,neg_one_smul,
      Prod.fst_neg,Prod.snd_neg] using he

end Strichartz.Free
