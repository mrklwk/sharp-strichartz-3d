module

public import Strichartz.PolarAngular
import all Strichartz.PolarAngular
public import Strichartz.PolarizedFields
import all Strichartz.PolarizedFields

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Polarized angular moments from free products in dimensions one and two -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Polar
open Lens

private theorem shift_out {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]

private theorem phase_sq (φ d : ℝ) :
    star (Complex.exp (↑φ * Complex.I) * ↑d) * (Complex.exp (↑φ * Complex.I) * ↑d)
    = (↑d : ℂ)^2 := by
  rw [Complex.star_def,Complex.conj_mul',norm_mul,Complex.norm_exp_ofReal_mul_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs,
    Complex.ofReal_pow]

private theorem coeff_sq {d : ℝ} (hd : 0 ≤ d) :
    star (↑(√d) : ℂ) * ↑(√d) = ↑d := by
  rw [Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt hd]

private theorem product_pair (k z p q r s : ℂ) :
    star (k * (z*p) * (z*q)) * (k * (z*r) * (z*s)) =
      (star z * z)^2 * (star k * k * (star (p*q) * (r*s))) := by
  simp only [star_mul]
  ring

private theorem product_triple (k z p q r a b c : ℂ) :
    star (k * (z*p) * (z*q) * (z*r)) * (k * (z*a) * (z*b) * (z*c)) =
      (star z * z)^3 * (star k * k * (star (p*(q*r)) * (a*(b*c)))) := by
  simp only [star_mul]
  ring

abbrev pairFree (p q : PlaneH) (z : ℝ × Plane) := planeRep p z * planeRep q z
abbrev tripleFree (p q r : LineH) (z : ℝ × ℝ) := lineRep p z * (lineRep q z * lineRep r z)

private theorem pairOsc_meas (p q : PlaneH) : Measurable (pairOsc p q) :=
  (measurable_const.mul (planeOsc_measurable p)).mul (planeOsc_measurable q)

private theorem tripleOsc_meas (p q r : LineH) : Measurable (tripleOsc p q r) :=
  ((measurable_const.mul (lineOsc_measurable p)).mul (lineOsc_measurable q)).mul
    (lineOsc_measurable r)

theorem pair_angular (p q r s : PlaneH)
    (hu : Integrable (fun z => star (pairFree p q z) * pairFree r s z) (volume.prod volume)) :
    Integrable (fun z => star (pairOsc p q z) * pairOsc r s z) (angle.prod volume) ∧
    (∫ z, star (pairOsc p q z) * pairOsc r s z ∂angle.prod volume) =
      4 * ∫ z, star (pairFree p q z) * pairFree r s z ∂volume.prod volume := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fun z => star (pairOsc p q z) * pairOsc r s z) :=
    (continuous_star.measurable.comp (pairOsc_meas p q)).mul (pairOsc_meas r s)
  have hh := angular (hu.const_mul ((2*π:ℝ):ℂ)) hm
  have he : ((2/π:ℝ):ℂ) * ((2*π:ℝ):ℂ) = 4 := by
    rw [← Complex.ofReal_mul,show 2 / π * (2 * π) = 4 by field_simp; ring]
    norm_num
  have hg (z : ℂ) : ((2/π:ℝ):ℂ) * (((2*π:ℝ):ℂ) * z) = 4*z := by rw [← mul_assoc,he]
  rw [← hg]
  erw [← integral_const_mul]
  apply hh
  · intro θ ht x
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [pairOsc,planeOsc,if_pos ht,planeFirst,pairFree,hd]
    rw [product_pair,phase_sq,coeff_sq (by positivity),Complex.ofReal_inv,← pow_mul]
  · intro θ ht x
    simp only [pairOsc,planeOsc,if_neg (shift_out ht),if_pos ht,add_sub_cancel_right]

theorem triple_angular (p q r a b c : LineH)
    (hu : Integrable (fun z => star (tripleFree p q r z) * tripleFree a b c z)
      (volume.prod volume)) :
    Integrable (fun z => star (tripleOsc p q r z) * tripleOsc a b c z) (angle.prod volume) ∧
    (∫ z, star (tripleOsc p q r z) * tripleOsc a b c z ∂angle.prod volume) =
      ((2*√3:ℝ):ℂ) * ∫ z, star (tripleFree p q r z) * tripleFree a b c z
        ∂volume.prod volume := by
  have hm : Measurable (fun z => star (tripleOsc p q r z) * tripleOsc a b c z) :=
    (continuous_star.measurable.comp (tripleOsc_meas p q r)).mul
      (tripleOsc_meas a b c)
  have hh := angular (hu.const_mul ((π*√3:ℝ):ℂ)) hm
  have he : ((2/π:ℝ):ℂ) * ((π*√3:ℝ):ℂ) = ((2*√3:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,show 2 / π * (π * √3) = 2 * √3 by field_simp]
  have hg (z : ℂ) : ((2/π:ℝ):ℂ) * (((π*√3:ℝ):ℂ) * z) = ((2*√3:ℝ):ℂ)*z := by
    rw [← mul_assoc,he]
  rw [← hg]
  erw [← integral_const_mul]
  apply hh
  · intro θ ht x
    have hd : Module.finrank ℝ ℝ + 2 = 3 := by simp
    have hc := cos_pos_of_mem_Ioo ht
    simp only [tripleOsc,lineOsc,if_pos ht,lineFirst,tripleFree,hd]
    rw [product_triple,phase_sq,coeff_sq (by positivity),← Real.sqrt_eq_rpow,
      ← Complex.ofReal_pow,inv_pow,Real.sq_sqrt hc.le,Complex.ofReal_inv]
  · intro θ ht x
    simp only [tripleOsc,lineOsc,if_neg (shift_out ht),if_pos ht,add_sub_cancel_right]

end Strichartz.Free.Polar
