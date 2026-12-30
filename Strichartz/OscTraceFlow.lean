module

public import Strichartz.OscTraceSeries
import all Strichartz.OscTraceSeries
public import Strichartz.OscFlow
import all Strichartz.OscFlow
public import Strichartz.OscTimeMass
import all Strichartz.OscTimeMass

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Continuous versions of the propagated line Hermites

The same Taylor coefficients can be taken in L² or in the scalar packet
at each point. This identifies a continuous representative, which can be
evaluated at zero without choosing values of an L² equivalence class.
-/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (t : ℝ)

def traceBase (ha : 0 < a.re) (t s : ℝ) : ℂ :=
  (↑‖packet ha 0‖:ℂ)⁻¹ * ((amp a / amp (a / denom a t)) *
    Complex.exp (-(a / denom a t) * (↑s:ℂ)^2 / 2))

theorem traceBase_cont : Continuous (traceBase ha t) := by unfold traceBase; fun_prop

theorem traceBase_ae :
    ⇑(lineFlow t (unitPacket ha 0)) =ᵐ[volume] traceBase ha t := by
  have hlin (c : ℂ) (v : LineH) :
      lineFlow t (c • v) = c • lineFlow t v := map_smul (DimFlow.evolve t) c v
  rw [unitPacket,hlin]
  filter_upwards [Lp.coeFn_smul (↑‖packet ha 0‖:ℂ)⁻¹ (lineFlow t (packet ha 0)),
    packet_flow ha 0 t] with s hs he
  rw [hs,Pi.smul_apply,smul_eq_mul,he]
  simp [traceBase,neg_div]

theorem traceBase_sq : ‖traceBase ha t 0‖^2 = nu a t / √π := by
  have h : (fun s => ‖traceBase ha t s‖^2) =ᵐ[volume]
      (fun s => nu a t / √π * Real.exp (-(nu a t)^2 * s^2)) := by
    filter_upwards [traceBase_ae ha t,flow_ground_sq ha 0 t] with s hs he
    simpa [shift_zero,center,hs] using he
  have he := Measure.eq_of_ae_eq h ((traceBase_cont ha t).norm.pow 2) (by fun_prop)
  simpa using congrFun he 0

def traceLinear (a : ℂ) (t s : ℝ) : ℂ := (↑(scale a):ℂ) / denom a t * ↑s

theorem gen_flow_ae (z : ℂ) : ∀ᵐ s : ℝ ∂volume, lineFlow t (gen ha z) s =
    traceBase ha t s * Complex.exp
      (traceLinear a t s * z + (-OscTime.ρ a t / 2) * z^2) := by
  have hz : gen ha z = shift ha 0 z := by
    simp [gen,shift,smul_smul,div_eq_mul_inv]
  rw [hz]
  filter_upwards [flow_shift ha 0 z t,traceBase_ae ha t] with s he hs
  rw [he,shift_zero,hs]
  simp only [center,Complex.zero_re,Complex.zero_im,zero_div,zero_mul,mul_zero,
    add_zero,Complex.ofReal_zero,sub_zero,traceLinear,OscTime.ρ,OscTime.d,denom]
  congr 2
  ring

private def evolvedSeries (ha : 0 < a.re) (t : ℝ) : FormalMultilinearSeries ℂ ℂ LineH :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    ((↑√(n.factorial:ℝ) : ℂ)⁻¹ • lineFlow t (h ha n))

private theorem evolved_coeff (n : ℕ) :
    (evolvedSeries ha t).coeff n = (↑√(n.factorial:ℝ) : ℂ)⁻¹ • lineFlow t (h ha n) := by
  simp [FormalMultilinearSeries.coeff,evolvedSeries]

private theorem evolved_analytic :
    HasFPowerSeriesAt (fun z => lineFlow t (gen ha z)) (evolvedSeries ha t) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z => ?_
  rw [zero_add]
  let L : LineH →L[ℂ] LineH := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  refine (L.hasSum (expansion (gen ha) (gram ha) (total ha) z)).congr_fun fun n => ?_
  rw [evolved_coeff,series_coeff,map_smul,map_smul]
  rfl

def traceFn (ha : 0 < a.re) (t : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  (↑√(n.factorial:ℝ):ℂ) * (traceBase ha t s *
    tracePoly (traceLinear a t s) (-OscTime.ρ a t / 2) n)

theorem traceFn_cont (n : ℕ) : Continuous (traceFn ha t n) := by
  unfold traceFn tracePoly traceLinear traceBase
  fun_prop

theorem traceFn_ae (n : ℕ) :
    ⇑(lineFlow t (h ha n)) =ᵐ[volume] traceFn ha t n := by
  have he := coefficient_ae (evolved_analytic ha t)
    (fun x => trace_series (traceBase ha t x) (traceLinear a t x) (-OscTime.ρ a t / 2))
    (gen_flow_ae ha t) n
  have hn : (↑√(n.factorial:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (show (0:ℝ) < n.factorial by
      exact_mod_cast Nat.factorial_pos n)).ne'
  filter_upwards [he,Lp.coeFn_smul (↑√(n.factorial:ℝ):ℂ)⁻¹ (lineFlow t (h ha n))]
    with s hs hm
  rw [evolved_coeff,hm,Pi.smul_apply,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars] at hs
  rw [traceFn,← hs,mul_inv_cancel_left₀ hn]

end Strichartz.Free.Gauss.Line.Fock.Basis
