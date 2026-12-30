module

public import Strichartz.LineFockEntire
import all Strichartz.LineFockEntire
public import Strichartz.LineFockFourier
import all Strichartz.LineFockFourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import all Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The resolution of the identity for normalized coherent line probes,
for any complex width with positive real part. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology FourierTransform
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

def area : Measure ℂ := ENNReal.ofReal π⁻¹ • volume

def energy (a : ℂ) (v : LineH) (x t : ℝ) :=
  ‖v t‖^2 * exp (-2*(x-scale a*t/2)^2)

theorem energy_nn (a : ℂ) (v : LineH) (x t : ℝ) : 0 ≤ energy a v x t := by
  unfold energy; positivity

variable {a : ℂ} (ha : 0 < a.re)

include ha in
theorem energy_eq (v : LineH) (x t : ℝ) :
    energy a v x t = (exp (2*x^2))⁻¹ * ‖probe a v x t‖^2 := by
  rw [energy,probe,norm_mul,mul_pow,Complex.norm_conj,kernel_sq,Complex.ofReal_re,
    mul_left_comm (exp _)⁻¹,← exp_neg,← exp_add]
  congr 2
  linear_combination -t^2/2 * scale_sq ha

theorem energy_integral (a : ℂ) (v : LineH) (t : ℝ) :
    (∫ x, energy a v x t) = ‖v t‖^2 * √(π/2) := by
  unfold energy
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => exp (-2*x^2)),integral_gaussian]

theorem energy_int (a : ℂ) (v : LineH) :
    Integrable (Function.uncurry (energy a v)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : Measurable (Function.uncurry (energy a v)) := by
    unfold Function.uncurry energy
    have hv := (Lp.stronglyMeasurable v).measurable
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun t => ?_
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 2)).comp_sub_right
      (scale a*t/2)).const_mul (‖v t‖^2)
  · simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (energy_nn _ _ _ _),
      energy_integral]
    exact (line_norm_integrable v).mul_const _

theorem energy_both (a : ℂ) (v : LineH) :
    (∫ x, ∫ t, energy a v x t) = ‖v‖^2 * √(π/2) := by
  rw [integral_integral_swap (energy_int a v)]
  simp_rw [energy_integral]
  rw [integral_mul_const,← norm_sq]

def planeValue (a : ℂ) (v : LineH) (p : ℝ × ℝ) :=
  overlap (transform a v) (p.1 + p.2*Complex.I)

include ha in
theorem plane_eq (v : LineH) (x y : ℝ) :
    planeValue a v (x,y) = (mass a*b)⁻¹ *
      ((exp (2*x^2))⁻¹ * ‖integralAt a v (x+y*Complex.I)‖^2) := by
  have hb : 0 < b := by norm_num [b]
  have hm := mass_pos ha
  unfold planeValue
  apply mul_left_cancel₀ hb.ne'
  rw [normalized ha]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
  field_simp

include ha in
theorem plane_inner (v : LineH) (x : ℝ) :
    (∫ y, planeValue a v (x,y)) = (mass a*b)⁻¹ *
      ((freq a)⁻¹ * ∫ t, energy a v x t) := by
  simp_rw [plane_eq ha v x,energy_eq ha v x]
  rw [integral_const_mul,integral_const_mul,(vertical ha v x).2,integral_const_mul]
  ring

include ha in
theorem plane_int (v : LineH) :
    Integrable (planeValue a v) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : Continuous (planeValue a v) := by
    unfold planeValue overlap
    have hc := (entire ha v).continuous
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun x => ?_
    simp_rw [plane_eq ha v x]
    exact (((vertical ha v x).1.const_mul _).const_mul _)
  · have hn (x y : ℝ) : 0 ≤ planeValue a v (x,y) := overlap_pos _ _
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _ _),plane_inner ha]
    exact (((energy_int a v).integral_prod_left.const_mul _).const_mul _)

include ha in
theorem balance : π⁻¹ * ((mass a*b)⁻¹ * ((freq a)⁻¹ * √(π/2))) = 1/b := by
  have hm := mass_pos ha
  have hs := scale_pos ha
  have hb : 0 < b := by norm_num [b]
  have he : mass a * scale a = 2 * √(π/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,scale_sq ha,mul_pow,sq_sqrt (by positivity : 0 ≤ π/2),mass,
      sq_sqrt (by positivity)]
    field_simp
  rw [freq]
  field_simp
  linarith only [he]

include ha in
theorem resolution (v : LineH) : (∫ z, overlap (transform a v) z ∂area) = ‖v‖^2/b := by
  have he : (∫ z, overlap (transform a v) z) = ∫ p, planeValue a v p := by
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
    simp only [planeValue,Complex.measurableEquivRealProd_apply,Complex.re_add_im]
  rw [area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,he,
    Measure.volume_eq_prod,integral_prod _ (plane_int ha v)]
  simp_rw [plane_inner ha v]
  rw [integral_const_mul,integral_const_mul,energy_both]
  linear_combination ‖v‖^2 * balance ha

end Strichartz.Free.Gauss.Line.Fock
