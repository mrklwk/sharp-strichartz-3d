module

public import Strichartz.SixRadialGamma
import all Strichartz.SixRadialGamma
public import Strichartz.PolarDensity
import all Strichartz.PolarDensity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Radial energy of sums of squares in even dimensions

The measure `law n` is the pushforward of Lebesgue measure on
`n+1` independent planes by the sum of their half squared norms. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six.Radial

def rho (n : ℕ) (s : ℝ) := (2*π)^(n+1)*s^n/(n.factorial:ℝ)
def law (n : ℕ) := halfLine.withDensity (fun s => ENNReal.ofReal (rho n s))

instance law_sigmaFinite (n : ℕ) : SigmaFinite (law n) := by
  unfold law
  infer_instance

theorem rho_continuous (n : ℕ) : Continuous (rho n) := by unfold rho; fun_prop

theorem rho_pos (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 < rho n s := by
  unfold rho
  positivity

theorem law_pos (n : ℕ) : ∀ᵐ s ∂law n, 0 < s :=
  (withDensity_absolutelyContinuous halfLine _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem law_zero : law 0 = ENNReal.ofReal (2*π) • halfLine := by
  simp [law,rho,withDensity_const]

private theorem half_energy : MeasurePreserving (fun t : ℝ => t/2) Polar.energy (law 0) := by
  let f := fun t : ℝ => t/2
  have hf : Measurable f := by unfold f; fun_prop
  have h : MeasurePreserving f volume (ENNReal.ofReal 2 • volume) := by
    refine ⟨hf,?_⟩
    have he : f = fun t : ℝ => (2⁻¹:ℝ) • t := by ext t; simp [f,div_eq_mul_inv,mul_comm]
    rw [he,Measure.map_addHaar_smul volume (by norm_num : (2⁻¹:ℝ) ≠ 0)]
    norm_num
  have hr := h.restrict_preimage (measurableSet_Ioi (a := (0:ℝ)))
  rw [show f ⁻¹' Ioi 0 = Ioi 0 by ext t; simp [f],Measure.restrict_smul] at hr
  refine ⟨hf,?_⟩
  change Measure.map f Polar.energy = _
  rw [Polar.energy,Measure.map_smul,hr.map_eq,smul_smul,← ENNReal.ofReal_mul pi_pos.le,
    mul_comm π,law_zero]
  exact hf.aemeasurable

theorem energy_base : MeasurePreserving (fun z : Plane₂ => ‖z‖^2/2) volume (law 0) :=
  half_energy.comp Polar.radial_preserving

theorem rho_integral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    2*π * (∫ s in Ioc 0 t, rho n s) = rho (n+1) t := by
  unfold rho
  rw [integral_div,integral_const_mul,← intervalIntegral.integral_of_le ht.le,integral_pow,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,zero_pow (Nat.succ_ne_zero _),sub_zero,
    pow_succ (2*π) (n+1)]
  field_simp

theorem law_cumulative (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2*π) * law n (Iio t) = ENNReal.ofReal (rho (n+1) t) := by
  have hi : Integrable (rho n) (volume.restrict (Ioc 0 t)) :=
    (rho_continuous n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioc 0 t))] rho n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (rho_pos n hs.1).le
  rw [law,withDensity_apply _ measurableSet_Iio,halfLine,
    Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← ENNReal.ofReal_mul (by positivity),rho_integral n ht]

end Strichartz.Free.Stability.Six
