module

public import Strichartz.LineFockWindow
import all Strichartz.LineFockWindow
public import Strichartz.MomentumFlow
import all Strichartz.MomentumFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Plancherel on every vertical line for the line Bargmann transform. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology FourierTransform
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

variable {a : ℂ} (ha : 0 < a.re)

theorem line_norm_integrable (v : LineH) : Integrable (fun t => ‖v t‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

include ha in
theorem probe_mem (v : LineH) (x : ℝ) : MemLp (probe a v x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (probe_integrable ha v x).1).mpr ?_
  refine ((line_norm_integrable v).mul_const (exp (2*x^2))).mono' ?_ ?_
  · exact (((probe_integrable ha v x).1.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),probe,norm_mul,Complex.norm_conj,
    mul_pow,kernel_shift ha,Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le ?_) (sq_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

def freq (a : ℂ) := scale a/(2*π)

include ha in
theorem freq_pos : 0 < freq a := div_pos (scale_pos ha) (by positivity)

theorem along (a : ℂ) (v : LineH) (x y : ℝ) :
    integralAt a v (x + y*Complex.I) = 𝓕⁻ (probe a v x) (freq a*y) := by
  rw [integralAt,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with t
  have he : ⟪t,freq a*y⟫_ℝ = freq a*y*t := rfl
  rw [he,smul_eq_mul,probe,kernel,probe,kernel,mul_left_comm,← Complex.exp_add]
  congr 2
  rw [freq]
  push_cast
  field_simp
  ring

include ha in
theorem vertical (v : LineH) (x : ℝ) :
    Integrable (fun y : ℝ => ‖integralAt a v (x+y*Complex.I)‖^2) ∧
    (∫ y : ℝ, ‖integralAt a v (x+y*Complex.I)‖^2) =
      (freq a)⁻¹ * ∫ t, ‖probe a v x t‖^2 := by
  let w : LineH := (probe_mem ha v x).toLp _
  have hw : ⇑w =ᵐ[volume] probe a v x := (probe_mem ha v x).coeFn_toLp
  have hf := Collision.inverse_fourier_ae w hw (probe_integrable ha v x)
  have he : (fun t => ‖(DimFlow.fourier ℝ).symm w t‖^2) =ᵐ[volume]
      fun t => ‖𝓕⁻ (probe a v x) t‖^2 := by
    filter_upwards [hf] with t ht
    rw [ht]
  have hi := (line_norm_integrable ((DimFlow.fourier ℝ).symm w)).congr he
  simp_rw [along]
  constructor
  · exact hi.comp_mul_left' (freq_pos ha).ne'
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕⁻ (probe a v x) t‖^2),
    ← integral_congr_ae he,← norm_sq,LinearIsometryEquiv.norm_map,
    abs_of_pos (inv_pos.mpr (freq_pos ha)),smul_eq_mul,norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht]

end Strichartz.Free.Gauss.Line.Fock
