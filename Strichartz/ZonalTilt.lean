module

public import Strichartz.SharpGaussSpectrumIntegral
import all Strichartz.SharpGaussSpectrumIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Changes of scale in the gamma law by exponential tilting. -/
noncomputable section
open Real MeasureTheory Set
namespace Strichartz.Free.Gauss.Zonal
open Spectrum

private def density (x : ℝ) :=
  (ENNReal.ofReal ((Gamma (3/2))⁻¹ * (exp (-x) * x^(1/2:ℝ)))).toReal

private theorem density_eq (x : ℝ) (hx : 0 < x) :
    density x = (Gamma (3/2))⁻¹ * (exp (-x) * √x) := by
  have hg := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)
  rw [density,ENNReal.toReal_ofReal (by positivity),Real.sqrt_eq_rpow]

private theorem density_scale {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    exp ((1-c)*x) * density x = (√c)⁻¹ * density (c*x) := by
  rw [density_eq x hx,density_eq _ (mul_pos hc hx),sqrt_mul hc.le,
    show -(c*x) = (1-c)*x + -x by ring,exp_add]
  have hs := sqrt_pos.mpr hc
  field_simp

private theorem measure_eq (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaLaw) = ∫ x in Ioi 0, f x * density x := by
  rw [gammaLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

theorem tilt (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x, exp ((1-c)*x)*f (c*x) ∂gammaLaw) = (c*√c)⁻¹ * ∫ x, f x ∂gammaLaw := by
  rw [measure_eq,measure_eq]
  calc
    _ = (√c)⁻¹ * (∫ x in Ioi 0, f (c*x) * density (c*x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      linear_combination f (c*x) * density_scale hc (show 0 < x from hx)
    _ = _ := by
      rw [integral_comp_mul_left_Ioi (fun x => f x * density x) 0 hc,
        mul_zero,smul_eq_mul,mul_inv_rev, mul_assoc]

private theorem int_eq (f : ℝ → ℝ) :
    Integrable f gammaLaw ↔ IntegrableOn (fun x => f x * density x) (Ioi 0) := by
  rw [gammaLaw,integrable_withDensity_iff (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem tilt_int (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (hf : Integrable f gammaLaw) :
    Integrable (fun x => exp ((1-c)*x) * f (c*x)) gammaLaw := by
  rw [int_eq] at hf ⊢
  have h : IntegrableOn (fun x => f (c*x) * density (c*x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => f x * density x) 0 hc).mpr
      (by rw [mul_zero]; exact hf)
  have hg : Integrable (fun x => (√c)⁻¹ * (f (c*x)*density (c*x))) (volume.restrict (Ioi 0)) :=
    Integrable.const_mul h _
  apply hg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  linear_combination -f (c*x) * density_scale hc (show 0 < x from hx)

end Strichartz.Free.Gauss.Zonal
