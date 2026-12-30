module

public import Strichartz.PolarAngular
import all Strichartz.PolarAngular
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Return from angular moments to ordinary space-time integrals -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Polar
open Lens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem inverse_dilate (f : E → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f (r • x)) = (r^Module.finrank ℝ E)⁻¹ * ∫ x, f x := by
  have hh : (∫ x, f (r • x)) = ∫ x, f x ∂Measure.map (fun x => r • x) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv f).symm
  rw [hh,Measure.map_addHaar_smul volume hr.ne',integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (by positivity),smul_eq_mul]

private theorem inverse_finite {f : E → ℝ} {r : ℝ} (hr : 0 < r) (hf : Integrable f) :
    Integrable (fun x => f (r • x)) := by
  let e := ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv : E ≃ᵐ E)
  apply (integrable_map_equiv e f).mp
  change Integrable f (Measure.map (fun x => r • x) volume)
  rw [Measure.map_addHaar_smul volume hr.ne']
  exact hf.smul_measure ENNReal.ofReal_ne_top

omit [BorelSpace E] in
private theorem inverse_window {v : ℝ × E → ℝ}
    (hv : Integrable v (angle.prod volume)) :
    Integrable v ((volume.restrict window).prod volume) := by
  rw [angle,Measure.prod_smul_left,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    Measure.restrict_prod_eq_prod_univ] at hv
  rw [Measure.restrict_prod_eq_prod_univ]
  refine hv.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro ⟨θ,x⟩ ⟨⟨ha,hb⟩,h₂⟩
  exact ⟨⟨ha,hb.le.trans (by linarith [pi_pos])⟩,h₂⟩

private theorem inverse_lens_integrable {u v : ℝ × E → ℝ}
    (hm : Measurable u) (hv : Integrable v (angle.prod volume))
    (hw : ∀ θ ∈ window, ∀ x, v (θ,x) =
      ((cos θ)⁻¹)^(Module.finrank ℝ E+2) * u (time θ,(cos θ)⁻¹ • x)) :
    Integrable u (volume.prod volume) := by
  have hw' (θ : ℝ) (ht : θ ∈ window) (x : E) :
      u (time θ,x) = cos θ ^ (Module.finrank ℝ E+2) * v (θ,cos θ • x) := by
    have hc := cos_pos_of_mem_Ioo ht
    rw [hw θ ht,inv_smul_smul₀ hc.ne',inv_pow,mul_inv_cancel_left₀ (by positivity)]
  have hi := inverse_window hv
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · apply ae_time
    filter_upwards [ae_restrict_mem measured,hi.prod_right_ae] with θ ht hθ
    apply ((inverse_finite (f := fun x => v (θ,x)) (cos_pos_of_mem_Ioo ht) hθ).const_mul
      (cos θ ^ (Module.finrank ℝ E+2))).congr
    exact Filter.Eventually.of_forall fun x => (hw' θ ht x).symm
  · have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measured deriv_time inj_time
      (fun t => ∫ x, ‖u (t,x)‖)
    rw [image_time,integrableOn_univ] at he
    apply he.mpr
    apply (hi.integral_norm_prod_left.const_mul (1/2)).congr
    filter_upwards [ae_restrict_mem measured] with θ ht
    have hc := cos_pos_of_mem_Ioo ht
    simp_rw [hw' θ ht,norm_mul,Real.norm_of_nonneg
      (by positivity : 0 ≤ cos θ ^ (Module.finrank ℝ E+2))]
    rw [integral_const_mul,inverse_dilate (fun x => ‖v (θ,x)‖) hc,
      abs_of_pos (by unfold rate; positivity : 0 < rate θ),smul_eq_mul]
    unfold rate
    rw [pow_add]
    field_simp

/-- Angular norm identities imply the corresponding space-time identities,
including integrability of the free moment on the entire real line. -/
theorem angular_inverse {u v : ℝ × E → ℝ} {k : ℝ} (hk : 0 < k)
    (hm : Measurable u) (hn : Measurable v) (hv : Integrable v (angle.prod volume))
    (hw : ∀ θ ∈ window, ∀ x, v (θ,x) =
      ((cos θ)⁻¹)^(Module.finrank ℝ E+2) * (k * u (time θ,(cos θ)⁻¹ • x)))
    (hr : ∀ θ ∈ window, ∀ x, v (θ+π,x) = v (θ,-x)) :
    Integrable u ∧ (∫ z, u z) = π/(2*k) * (∫ z, v z ∂angle.prod volume) := by
  rw [Measure.volume_eq_prod]
  have hu := inverse_lens_integrable (u := fun z => k * u z) (measurable_const.mul hm) hv hw
  have hi := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk.ne') u).mp hu
  have hh := angular (v := fun z => ↑(v z)) (hu.ofReal (𝕜 := ℂ))
    (Complex.continuous_ofReal.measurable.comp hn)
  have hs (θ : ℝ) (ht : θ ∈ window) (x : E) :
      (↑(v (θ,x)) : ℂ) = (↑(cos θ) : ℂ)⁻¹ ^ (Module.finrank ℝ E+2) *
        ↑(k * u (time θ,(cos θ)⁻¹ • x)) := by
    rw [hw θ ht,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  have he := (hh hs (fun θ ht x => congrArg Complex.ofReal (hr θ ht x))).2
  erw [integral_complex_ofReal,integral_complex_ofReal (f := fun z => k * u z),← Complex.ofReal_mul,
    Complex.ofReal_inj,integral_const_mul] at he
  refine ⟨hi,?_⟩
  rw [he]
  field_simp

end Strichartz.Free.Polar
