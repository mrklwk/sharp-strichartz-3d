module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Square-integrable kernels for Gaussian cutoffs in space and frequency -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
theorem cutoff_memLp (n : ℕ) : MemLp (fun x : E => (mask n x : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    ((continuous_mask n).measurable.complex_ofReal.aestronglyMeasurable)).mpr
  let c := 2 / ((n:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (c:ℂ)) (by simpa using hc) 0 (0 : E)
  refine h.norm.congr ?_
  filter_upwards with x
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_exp]
  unfold mask
  rw [sq (Real.exp _),← Real.exp_add]
  have he : -(c:ℂ) * (‖x‖:ℂ)^2 + 0 * (⟪(0:E),x⟫_ℝ:ℂ) =
      ((-‖x‖^2 / ((n:ℝ)+1) + -‖x‖^2 / ((n:ℝ)+1) : ℝ) : ℂ) := by
    unfold c
    push_cast
    ring
  rw [he,Complex.ofReal_re]

def cutoffKernel (n : ℕ) (z : E × E) : ℂ :=
  (mask n z.2 : ℂ) * Complex.exp (↑(-2*π*⟪z.1,z.2⟫_ℝ) * Complex.I) * (mask n z.1 : ℂ)

variable (E) in
theorem cutoffKernel_mem (n : ℕ) :
    MemLp (cutoffKernel n : E × E → ℂ) 2 (volume.prod volume) := by
  have h := cutoff_memLp E n
  have h2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hc : Continuous (cutoffKernel n : E × E → ℂ) := by
    unfold cutoffKernel mask
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  refine (h2.mul_prod h2).congr (.of_forall fun z => ?_)
  simp only [cutoffKernel,norm_mul,mul_pow,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact mul_comm _ _

end Strichartz.Free.Smooth
