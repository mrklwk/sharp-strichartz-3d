module

public import Strichartz.PolarDefs
import all Strichartz.PolarDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Lens changes of variables for multilinear integrals

The scalar factor of degree d+2 absorbs both the spatial Jacobian in dimension d
and the derivative of the lens time. Reflection supplies the second half-period.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Polar
open Lens

private theorem time_good {P : ℝ → Prop} (h : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ θ ∂volume.restrict window, P (time θ) := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured]
  let q := fun t : ℝ => arctan (2*t)
  have hd : DifferentiableOn ℝ q {t | ¬ P t} := by
    exact (show DifferentiableOn ℝ (fun t : ℝ => 2*t) {t | ¬ P t} by fun_prop).arctan
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  intro θ hθ
  refine ⟨time θ,hθ.1,?_⟩
  dsimp [q,time]
  rw [show 2*(tan θ/2) = tan θ by ring]
  exact arctan_tan hθ.2.1 hθ.2.2

private theorem period_good {P : ℝ → Prop} (h : ∀ᵐ θ ∂volume.restrict window, P θ)
    (hr : ∀ θ ∈ window, P θ → P (θ+π)) : ∀ᵐ θ ∂volume.restrict period, P θ := by
  have h₀ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have h₁ : π/2 ≤ π/2+π := by linarith [pi_pos]
  rw [period, ← Ioc_union_Ioc_eq_Ioc h₀ h₁, ae_restrict_union_iff,
      ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
  refine ⟨h,?_⟩
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured] at h
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hd : DifferentiableOn ℝ (fun t : ℝ => t+π) ({t | ¬ P t} ∩ window) := by fun_prop
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  intro θ hθ
  have ht : θ-π ∈ window := ⟨by linarith [hθ.2.1], by linarith [hθ.2.2]⟩
  refine ⟨θ-π, ⟨fun hh => hθ.1 ?_,ht⟩,sub_add_cancel _ _⟩
  simpa using hr (θ-π) ht hh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem period_lift (P G : ℝ → A) (hi : Integrable P)
    (hw : ∀ θ ∈ window, G θ = (2:ℝ) • (|rate θ| • P (time θ)))
    (hr : ∀ θ ∈ window, G (θ+π) = G θ) :
    IntegrableOn G period ∧ (∫ θ in period, G θ) = (4:ℝ) • (∫ t, P t) := by
  have h₀ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have h₁ : π/2 ≤ π/2+π := by linarith [pi_pos]
  have htime := integrableOn_image_iff_integrableOn_abs_deriv_smul measured deriv_time inj_time P
  rw [image_time,integrableOn_univ] at htime
  have hwe : G =ᵐ[volume.restrict window] fun θ => (2:ℝ) • (|rate θ| • P (time θ)) :=
    (ae_restrict_mem measured).mono hw
  have hre : (fun θ => G (θ+π)) =ᵐ[volume.restrict window] G :=
    (ae_restrict_mem measured).mono hr
  have ha : Integrable G (volume.restrict window) :=
    ((htime.mp hi).smul (2:ℝ)).congr hwe.symm
  have hb := ha.congr hre.symm
  rw [window,restrict_Ioo_eq_restrict_Ioc] at ha hb
  have hia := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr ha
  have hib := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr hb
  rw [IntervalIntegrable.comp_add_right_iff,show -(π/2)+π = π/2 by ring] at hib
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (h₀.trans h₁)).mp
    (hia.trans hib),?_⟩
  have he := integral_image_eq_integral_abs_deriv_smul measured deriv_time inj_time P
  rw [image_time,setIntegral_univ] at he
  have hshift := intervalIntegral.integral_comp_add_right (a := -(π/2)) (b := π/2) G π
  rw [show -(π/2)+π = π/2 by ring] at hshift
  unfold period
  rw [← intervalIntegral.integral_of_le (h₀.trans h₁),
    ← intervalIntegral.integral_add_adjacent_intervals hia hib,← hshift,
    intervalIntegral.integral_of_le h₀,intervalIntegral.integral_of_le h₀,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  change (∫ θ in window, G θ) + (∫ θ in window, G (θ+π)) = _
  rw [integral_congr_ae hre,integral_congr_ae hwe,integral_smul,← he,← add_smul]
  norm_num

private theorem scale (f : E → A) {r : ℝ} (hr : r ≠ 0) :
    (∫ x, f (r • x)) = |(r^Module.finrank ℝ E)⁻¹| • ∫ x, f x := by
  have hh : (∫ x, f (r • x)) = ∫ x, f x ∂Measure.map (fun x => r • x) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv f).symm
  rw [hh,Measure.map_addHaar_smul volume hr,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

omit [NormedSpace ℝ A] in
private theorem scale_finite {f : E → A} {r : ℝ} (hr : r ≠ 0) (hf : Integrable f) :
    Integrable (fun x => f (r • x)) := by
  let e := ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv : E ≃ᵐ E)
  apply (integrable_map_equiv e f).mp
  change Integrable f (Measure.map (fun x => r • x) volume)
  rw [Measure.map_addHaar_smul volume hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem lift_slices {u v : ℝ × E → A} (hu : Integrable u (volume.prod volume))
    (hw : ∀ θ ∈ window, ∀ x, v (θ,x) =
      ((cos θ)⁻¹)^(Module.finrank ℝ E+2) • u (time θ,(cos θ)⁻¹ • x))
    (hr : ∀ θ ∈ window, ∀ x, v (θ+π,x) = v (θ,-x)) :
    IntegrableOn (fun θ => ∫ x, v (θ,x)) period ∧
    (∫ θ in period, ∫ x, v (θ,x)) = (4:ℝ) • (∫ t, ∫ x, u (t,x)) := by
  apply period_lift _ _ hu.integral_prod_left
  · intro θ ht
    have hc := cos_pos_of_mem_Ioo ht
    simp_rw [hw θ ht]
    rw [integral_smul,scale (fun x => u (time θ,x)) (inv_ne_zero hc.ne'),
      smul_smul,smul_smul,
      abs_of_pos (by positivity : 0 < (((cos θ)⁻¹)^Module.finrank ℝ E)⁻¹),
      abs_of_pos (by unfold rate; positivity : 0 < rate θ)]
    congr 1
    unfold rate
    rw [pow_add]
    field_simp
  · intro θ ht
    simp_rw [hr θ ht]
    simpa [abs_inv,abs_pow] using
      scale (fun x => v (θ,x)) (show (-1:ℝ) ≠ 0 by norm_num)

private theorem finite_slices {u v : ℝ × E → ℂ} (hu : Integrable u (volume.prod volume))
    (hw : ∀ θ ∈ window, ∀ x, v (θ,x) =
      ((cos θ)⁻¹)^(Module.finrank ℝ E+2) • u (time θ,(cos θ)⁻¹ • x))
    (hr : ∀ θ ∈ window, ∀ x, v (θ+π,x) = v (θ,-x)) :
    ∀ᵐ θ ∂volume.restrict period, Integrable (fun x : E => v (θ,x)) volume := by
  have hh : ∀ᵐ t ∂volume, Integrable (fun x : E => u (t,x)) volume :=
    (integrable_prod_iff hu.aestronglyMeasurable).mp hu |>.1
  have ha := time_good hh
  refine period_good (P := fun θ => Integrable (fun x : E => v (θ,x)) volume) ?_ ?_
  · refine (ha.and (ae_restrict_mem (μ := volume) measured)).mono ?_
    intro θ hθ
    have hc := cos_pos_of_mem_Ioo hθ.2
    have hh := scale_finite (f := fun x => u (time θ,x)) (inv_ne_zero hc.ne') hθ.1
    apply (hh.smul (((cos θ)⁻¹)^(Module.finrank ℝ E+2))).congr
    exact Filter.Eventually.of_forall fun x => (hw θ hθ.2 x).symm
  · intro θ ht hi
    apply (scale_finite (f := fun x => v (θ,x)) (show (-1:ℝ) ≠ 0 by norm_num) hi).congr
    exact Filter.Eventually.of_forall fun x => by simp [hr θ ht]

/-- A dimension-independent lens identity for integrable multilinear densities. -/
theorem angular {u v : ℝ × E → ℂ} (hu : Integrable u (volume.prod volume)) (hm : Measurable v)
    (hw : ∀ θ ∈ window, ∀ x, v (θ,x) =
      ((↑(cos θ) : ℂ)⁻¹)^(Module.finrank ℝ E+2) * u (time θ,(cos θ)⁻¹ • x))
    (hr : ∀ θ ∈ window, ∀ x, v (θ+π,x) = v (θ,-x)) :
    Integrable v (angle.prod volume) ∧
    (∫ z, v z ∂angle.prod volume) = ((2/π:ℝ):ℂ) * ∫ z, u z ∂volume.prod volume := by
  have hwr (θ : ℝ) (ht : θ ∈ window) (x : E) :
      v (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ E+2) • u (time θ,(cos θ)⁻¹ • x) := by
    rw [hw θ ht,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv]
  have hv : Integrable v ((volume.restrict period).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact finite_slices hu hwr hr
    · refine (lift_slices (v := fun z => ‖v z‖) hu.norm ?_ ?_).1
      · intro θ ht x
        have hc := cos_pos_of_mem_Ioo ht
        try dsimp only
        rw [hw θ ht,norm_mul,norm_pow,norm_inv,Complex.norm_real,
          Real.norm_of_nonneg hc.le,smul_eq_mul]
      · intro θ ht x
        try dsimp only
        rw [hr θ ht]
  rw [angle,Measure.prod_smul_left]
  refine ⟨hv.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),integral_prod _ hv,
    integral_prod _ hu,(lift_slices hu hwr hr).2,smul_smul,
    show (2*π)⁻¹ * 4 = 2 / π by field_simp; ring]
  exact Complex.real_smul

end Strichartz.Free.Polar
