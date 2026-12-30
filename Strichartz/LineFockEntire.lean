module

public import Strichartz.LineFockWindow
import all Strichartz.LineFockWindow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The full family of translated and modulated line Gaussians as a
normalized coherent overlap. Holomorphy follows by exponential tilting. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

variable {a : ℂ} (ha : 0 < a.re)

theorem probe_add (a : ℂ) (v : LineH) (z w : ℂ) (t : ℝ) :
    probe a v (z+w) t = probe a v z t * Complex.exp (w * ↑(scale a*t)) := by
  unfold probe kernel
  rw [add_mul,← add_assoc,Complex.exp_add _ (w * _),mul_assoc]

include ha in
theorem integral_entire (v : LineH) : Differentiable ℂ (integralAt a v) := by
  intro z
  change DifferentiableAt ℂ (fun w => ∫ t, probe a v w t) z
  have hm : Measurable (fun t : ℝ => scale a*t) := by fun_prop
  have he : ∀ᶠ w : ℂ in 𝓝 0, Integrable
      (fun t => probe a v z t * Complex.exp (w * ↑(scale a*t))) := by
    refine .of_forall fun w => ?_
    simp_rw [← probe_add]
    exact probe_integrable ha v (z+w)
  have hd := (exp_derivative hm he).2.differentiableAt
  simp_rw [← probe_add] at hd
  have h : DifferentiableAt ℂ (fun w => ∫ t, probe a v (z+w) t) (z-z) := by
    rw [sub_self]; exact hd
  simpa only [Function.comp_def,add_sub_cancel,integralAt] using
    h.comp z (f := fun y => y-z) ((hasDerivAt_id' z).differentiableAt.sub_const z)

include ha in
theorem entire (v : LineH) : Differentiable ℂ (transform a v) := by
  unfold transform
  have hi := integral_entire ha v
  fun_prop

include ha in
theorem normalized (v : LineH) (z : ℂ) :
    b * overlap (transform a v) z =
      ‖integralAt a v z‖^2 / (exp (2*z.re^2)*mass a) := by
  have hb : 0 < b := by norm_num [b]
  have hm := mass_pos ha
  have he : exp (-‖z‖^2) * ‖Complex.exp (-z^2/2)‖^2 = (exp (2*z.re^2))⁻¹ := by
    rw [Complex.norm_exp,← exp_natCast_mul,← exp_add,← exp_neg,Complex.sq_norm,Complex.normSq_apply]
    congr 1
    simp only [Complex.div_ofNat_re,Complex.neg_re,sq,Complex.mul_re,Nat.cast_ofNat]
    ring
  rw [overlap,transform,norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_sqrt (by positivity)]
  rw [mul_comm (‖integralAt a v z‖^2),← mul_div_assoc,← mul_assoc (exp _),he]
  field_simp

def unitPacket (ha : 0 < a.re) (z : ℂ) : LineH := (↑‖packet ha z‖:ℂ)⁻¹ • packet ha z

theorem unit_width (z : ℂ) : Width a (unitPacket ha z) := by
  have hn := packet_ne ha z
  let L : ℝ →L[ℝ] ℂ := (z * (scale a:ℂ)) • Complex.ofRealCLM
  refine ⟨?_,ha,(↑‖packet ha z‖:ℂ)⁻¹,L,by simp [hn],?_⟩
  · rw [unitPacket,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  filter_upwards [Lp.coeFn_smul (↑‖packet ha z‖:ℂ)⁻¹ (packet ha z), packet_ae ha z] with t ht he
  rw [unitPacket,ht,Pi.smul_apply,smul_eq_mul,he,kernel]
  have h : L t = z * (scale a:ℂ) * (t:ℂ) := rfl
  rw [h,Complex.ofReal_mul,Real.norm_eq_abs,← Complex.ofReal_pow |t|,sq_abs,
    Complex.ofReal_pow,mul_assoc z]

theorem coherent (v : LineH) (z : ℂ) :
    b * overlap (transform a v) z = ‖⟪v,unitPacket ha z⟫_ℂ‖^2 := by
  rw [normalized ha,integral_inner ha,← packet_sq ha,unitPacket,inner_smul_right,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mul_pow,inv_pow,div_eq_mul_inv,mul_comm]

end Strichartz.Free.Gauss.Line.Fock
