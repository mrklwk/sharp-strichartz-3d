module

public import Strichartz.HermiteFlowPhase
import all Strichartz.HermiteFlowPhase
public import Strichartz.HermiteWeightedMatrix
import all Strichartz.HermiteWeightedMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Every shifted Hermite mode under the actual free Schrödinger flow. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)

def shiftedFlowSeries : FormalMultilinearSeries ℂ ℂ LineH :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    ((↑√(n.factorial:ℝ):ℂ)⁻¹ • lineFlow t (shifted ha c n))

theorem shifted_flow_coefficient (n : ℕ) :
    (shiftedFlowSeries ha c t).coeff n =
      (↑√(n.factorial:ℝ):ℂ)⁻¹ • lineFlow t (shifted ha c n) := by
  simp [FormalMultilinearSeries.coeff,shiftedFlowSeries]

theorem shifted_flow_analytic :
    HasFPowerSeriesAt (fun z => lineFlow t (shift ha c z)) (shiftedFlowSeries ha c t) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z => ?_
  rw [zero_add]
  let L : LineH →L[ℂ] LineH := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  refine (L.hasSum (expansion (shift ha c) (shift_gram ha c) (shift_total ha c) z)).congr_fun
    fun n => ?_
  rw [shifted_flow_coefficient,series_coeff,map_smul,map_smul]
  rfl

theorem shifted_flow_wave (z : ℂ) : ∀ᵐ x : ℝ ∂volume,
    lineFlow t (shift ha c z) x = lineFlow t (shift ha c 0) x *
      wave (↑(√2 * (nu a t * (x-center a c t))):ℂ) (modePhase a t*z) := by
  filter_upwards [flow_shift ha c z t] with x hx
  rw [hx,flow_linear_phase ha t,wave]
  congr 2
  change _ = _ - _
  rw [mul_pow,modePhase_sq ha]
  change _ = _ - conj (denom a t) / denom a t * z^2 / 2
  push_cast
  ring

theorem shifted_flow_hermite (n : ℕ) : ∀ᵐ x : ℝ ∂volume,
    lineFlow t (shifted ha c n) x = lineFlow t (shift ha c 0) x * modePhase a t^n *
      (↑((realHermite n).eval (nu a t * (x-center a c t))):ℂ) /
        (↑√(n.factorial:ℝ):ℂ) := by
  have he := coefficient_ae (shifted_flow_analytic ha c t)
    (fun x => (scaled_wave_analytic (↑(√2*(nu a t*(x-center a c t))):ℂ)
      (modePhase a t)).const_smul (c:=lineFlow t (shift ha c 0) x))
    (shifted_flow_wave ha c t) n
  have hs : (↑√(n.factorial:ℝ):ℂ)^2 = (n.factorial:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n.factorial)
  have hn : (↑√(n.factorial:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))).ne'
  filter_upwards [he,Lp.coeFn_smul (↑√(n.factorial:ℝ):ℂ)⁻¹
    (lineFlow t (shifted ha c n))] with x hx hy
  rw [shifted_flow_coefficient,hy,Pi.smul_apply,smul_eq_mul] at hx
  change (↑√(n.factorial:ℝ):ℂ)⁻¹ * lineFlow t (shifted ha c n) x =
    lineFlow t (shift ha c 0) x *
      (scaledWaveSeries (↑(√2*(nu a t*(x-center a c t))):ℂ) (modePhase a t)).coeff n at hx
  rw [scaled_wave_coefficient,hermite_real_cast,← realHermite_eval,← hs] at hx
  field_simp at hx ⊢
  linear_combination hx

end Strichartz.Free.Gauss.Line.Fock.Basis
