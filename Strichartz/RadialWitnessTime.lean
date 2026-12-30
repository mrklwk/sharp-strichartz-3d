module

public import Strichartz.RadialWitnessArc
import all Strichartz.RadialWitnessArc
public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Physical Gaussian time phase and local arc transport

For every positive real width, the free-time density and phase pull back
to the uniform oscillator angle measure. The identity applies on any
measurable subset of the lens window, so it retains an actual time arc. -/
noncomputable section
open MeasureTheory Real Set
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.OscTime

def localTime (r θ : ℝ) := Lens.time θ/r

theorem localTime_denominator {r θ : ℝ} (hr : 0<r) (hθ : θ∈Lens.window) :
    d (r:ℂ) (localTime r θ) = Complex.exp ((θ:ℂ)*Complex.I)/(cos θ:ℂ) := by
  have hc : (cos θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (cos_pos_of_mem_Ioo hθ).ne'
  have hr' : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [d,localTime,Lens.time,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    tan_eq_sin_div_cos]
  rw [Complex.ofReal_cos] at hc
  push_cast
  field_simp

theorem localTime_phase {r θ : ℝ} (hr : 0<r) (hθ : θ∈Lens.window) :
    ρ (r:ℂ) (localTime r θ) = Complex.exp (-2*Complex.I*(θ:ℂ)) := by
  have hc : (cos θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (cos_pos_of_mem_Ioo hθ).ne'
  rw [ρ,localTime_denominator hr hθ,map_div₀,Complex.conj_ofReal,
    div_div_div_cancel_right₀ hc,← Complex.exp_conj,← Complex.exp_sub]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem localTime_density {r θ : ℝ} (hr : 0<r) (hθ : θ∈Lens.window) :
    (Lens.rate θ/r)*μ (r:ℂ) (localTime r θ) = 1/π := by
  have hc := cos_pos_of_mem_Ioo hθ
  rw [μ,localTime_denominator hr hθ,norm_div,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real,Real.norm_of_nonneg hc.le,Complex.ofReal_re,Lens.rate]
  field_simp

/-- A change of variables for the genuine free-time Gaussian phase and measure. -/
theorem physical_time_arc_integral {r : ℝ} (hr : 0<r) {A : Set ℝ}
    (hA : MeasurableSet A) (hAW : A⊆Lens.window) (f : ℂ → ℂ) :
    (∫ t in localTime r '' A, (μ (r:ℂ) t:ℂ)*f (ρ (r:ℂ) t)) =
      (1/π:ℂ) * ∫ θ in A, f (Complex.exp (-2*Complex.I*(θ:ℂ))) := by
  have hd (θ : ℝ) (hθ : θ∈A) :
      HasDerivWithinAt (localTime r) (Lens.rate θ/r) A θ :=
    ((Lens.deriv_time θ (hAW hθ)).div_const r).mono hAW
  have hi : InjOn (localTime r) A := by
    intro x hx y hy he
    apply Lens.inj_time (hAW hx) (hAW hy)
    exact (div_left_inj' hr.ne').mp he
  rw [integral_image_eq_integral_abs_deriv_smul hA hd hi]
  calc
    _ = ∫ θ in A, (1/π:ℂ)*f (Complex.exp (-2*Complex.I*(θ:ℂ))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA] with θ hθ
      have ht := hAW hθ
      have hc := cos_pos_of_mem_Ioo ht
      have hrate : 0<Lens.rate θ/r := by unfold Lens.rate; positivity
      rw [abs_of_pos hrate]
      erw [Complex.real_smul]
      rw [localTime_phase hr ht,← mul_assoc,← Complex.ofReal_mul,localTime_density hr ht]
      simp only [Complex.ofReal_div,Complex.ofReal_one]
    _ = _ := integral_const_mul _ _

end Strichartz.Free.Stability.SixProbe.RadialWitness
