module

public import Strichartz.OscFlow
import all Strichartz.OscFlow
public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase
public import Strichartz.HermiteWave
import all Strichartz.HermiteWave

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The phase and spatial coordinate of the propagated Hermite basis. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

def modePhase (a : ℂ) (t : ℝ) : ℂ := (‖denom a t‖:ℂ) / denom a t

variable {a : ℂ} (ha : 0 < a.re)
include ha

theorem modePhase_norm (t : ℝ) : ‖modePhase a t‖ = 1 := by
  rw [modePhase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (denom_ne ha t))

theorem modePhase_cont : Continuous (modePhase a) := by
  have hd : Continuous (denom a) := by unfold denom; fun_prop
  exact (Complex.continuous_ofReal.comp hd.norm).div hd (denom_ne ha)

theorem modePhase_sq (t : ℝ) : modePhase a t ^ 2 = OscTime.ρ a t := by
  have hn := denom_ne ha t
  rw [modePhase,div_pow,← Complex.mul_conj']
  change denom a t * conj (denom a t) / denom a t ^ 2 = conj (denom a t) / denom a t
  field_simp

theorem flow_linear_phase (t : ℝ) :
    (↑(scale a):ℂ) / denom a t = (↑(√2 * nu a t):ℂ) * modePhase a t := by
  have hn : (↑‖denom a t‖:ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (denom_ne ha t)
  have hs : scale a = √2 * √a.re := by
    exact Real.sqrt_mul (by norm_num) _
  rw [hs,nu,modePhase]
  push_cast
  field_simp

omit ha in
def scaledWaveSeries (u w : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (waveSeries u).compContinuousLinearMap (w • ContinuousLinearMap.id ℂ ℂ)

omit ha in
theorem scaled_wave_analytic (u w : ℂ) :
    HasFPowerSeriesAt (fun z => wave u (w*z)) (scaledWaveSeries u w) 0 := by
  have hh : HasFPowerSeriesAt (wave u) (waveSeries u)
      ((w • ContinuousLinearMap.id ℂ ℂ) 0) := by simpa using wave_analytic u
  have h := hh.compContinuousLinearMap
  simpa only [_root_.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,mul_zero,Function.comp_def,scaledWaveSeries] using h

omit ha in
theorem scaled_wave_coefficient (u w : ℂ) (n : ℕ) :
    (scaledWaveSeries u w).coeff n = w^n * aeval u (hermite n)/(n.factorial:ℂ) := by
  simp [scaledWaveSeries,FormalMultilinearSeries.coeff,waveSeries,
    FormalMultilinearSeries.compContinuousLinearMap,FormalMultilinearSeries.ofScalars,
    smul_eq_mul,mul_comm,mul_left_comm,div_eq_mul_inv]

end Strichartz.Free.Gauss.Line.Fock.Basis
