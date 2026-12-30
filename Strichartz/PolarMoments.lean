module

public import Strichartz.PolarInverse
import all Strichartz.PolarInverse
public import Strichartz.DensePlaneField
import all Strichartz.DensePlaneField

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exact free moments behind the sharp inequalities on the plane and the line -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens ProductL2

private theorem period_shift {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

theorem PlaneProjection.free_moment {S : Set PlaneH} (h : PlaneProjection S) (p : PlaneH) :
    Integrable (fun z => ‖planeRep p z‖^4) ∧
    (∫ z, ‖planeRep p z‖^4) = 1/4 * ‖pairProj S p p‖^2 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fourthField p p) := by
    rw [← pairOsc_sq]
    exact (measurable_pairOsc p p).norm.pow_const (2:ℕ)
  obtain ⟨hi,he⟩ := h p p
  have how (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p p (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ Plane+2) *
        (2*π * ‖planeRep p (time θ,(cos θ)⁻¹ • x)‖^4) := by
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_pos ht,planeFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p p (θ+π,x) = fourthField p p (θ,-x) := by
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_neg (period_shift ht),
      if_pos ht,add_sub_cancel_right]
  have hf := Polar.angular_inverse (u := fun z => ‖planeRep p z‖^4)
    (show 0 < 2*π by positivity) ((planeRep_measurable p).norm.pow_const (4:ℕ)) hm hi how hor
  refine ⟨hf.1,hf.2.trans ?_⟩
  rw [he,show π/(2*(2*π)) = 1/4 by field_simp; ring]

theorem LineProjection.free_moment {S : Set LineH} (h : LineProjection S) (p : LineH) :
    Integrable (fun z => ‖lineRep p z‖^6) ∧
    (∫ z, ‖lineRep p z‖^6) = 1/(2*√3) * ‖threeProj S p p p‖^2 := by
  have hm : Measurable (sixthField p p p) := by
    rw [← tripleOsc_sq]
    exact (measurable_tripleOsc p p p).norm.pow_const (2:ℕ)
  obtain ⟨hi,he⟩ := h p p p
  have how (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p p (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ ℝ+2) *
        (π*√3 * ‖lineRep p (time θ,(cos θ)⁻¹ • x)‖^6) := by
    have hc := cos_pos_of_mem_Ioo ht
    have hd : Module.finrank ℝ ℝ + 2 = 3 := by simp
    simp only [sixthField,lineOsc,if_pos ht,lineFirst,norm_mul,Complex.norm_exp_ofReal_mul_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hd,← Real.sqrt_eq_rpow,
      inv_pow,Real.sq_sqrt hc.le]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : ℝ) :
      sixthField p p p (θ+π,x) = sixthField p p p (θ,-x) := by
    simp only [sixthField,lineOsc,if_neg (period_shift ht),if_pos ht,add_sub_cancel_right]
  have hf := Polar.angular_inverse (u := fun z => ‖lineRep p z‖^6)
    (show 0 < π*√3 by positivity) ((lineRep_measurable p).norm.pow_const (6:ℕ)) hm hi how hor
  refine ⟨hf.1,hf.2.trans ?_⟩
  rw [he,show π/(2*(π*√3)) = 1/(2*√3) by field_simp]

end Strichartz.Free
