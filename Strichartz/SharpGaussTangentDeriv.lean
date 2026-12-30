module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import all Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import all Mathlib.Analysis.Calculus.LocalExtr.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Complex first variation of exponentially tilted integrals

Two real tilts of opposite signs dominate the derivative on a complex
neighborhood. The resulting holomorphic derivative controls both changes
in the modulus and modulations.
-/
noncomputable section
open MeasureTheory Real Filter Metric
open scoped Topology ComplexConjugate
namespace Strichartz.Free.Gauss

private theorem exp_dom {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r/2) (t : ℝ) :
    Real.exp (z.re*t) * |t| ≤ 2/r * (Real.exp (r*t) + Real.exp (-r*t)) := by
  have hm : z.re*t ≤ r/2 * |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)
  have ht : |t| ≤ 2/r * Real.exp (r/2 * |t|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [Real.add_one_le_exp (r/2 * |t|)]
  refine (mul_le_mul (Real.exp_le_exp.mpr hm) ht (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add,show r/2*|t|+r/2*|t| = r*|t| by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem exp_derivative {φ : X → ℂ} {T : X → ℝ} (hT : Measurable T)
    (he : ∀ᶠ z : ℂ in 𝓝 0, Integrable (fun x => φ x * Complex.exp (z * ↑(T x))) μ) :
    Integrable (fun x => φ x * ↑(T x)) μ ∧
    HasDerivAt (fun z : ℂ => ∫ x, φ x * Complex.exp (z * ↑(T x)) ∂μ)
      (∫ x, φ x * ↑(T x) ∂μ) 0 := by
  let F := fun (z : ℂ) x => φ x * Complex.exp (z * ↑(T x))
  let D := fun (z : ℂ) x => F z x * ↑(T x)
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp he
  have hp : Integrable (F r) μ := hh (by simp [Real.norm_of_nonneg hr.le])
  have hn : Integrable (F (-↑r)) μ := hh (by simp [Real.norm_of_nonneg hr.le])
  have h₀ : Integrable (F 0) μ := he.self_of_nhds
  have hd : AEStronglyMeasurable (D 0) μ :=
    h₀.1.mul hT.complex_ofReal.aestronglyMeasurable
  have hb := (hp.norm.add hn.norm).const_mul (2/r)
  have hm : ∀ᵐ x ∂μ, ∀ z ∈ closedBall (0:ℂ) (r/2),
      ‖D z x‖ ≤ 2/r * (‖F r x‖ + ‖F (-↑r) x‖) := by
    refine ae_of_all _ fun x z hz => ?_
    rw [mem_closedBall,dist_zero_right] at hz
    have h := mul_le_mul_of_nonneg_left (exp_dom hr hz (T x)) (norm_nonneg (φ x))
    simp only [D,F,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.ofReal_re,Complex.neg_re,Complex.norm_real,Real.norm_eq_abs]
    linarith only [h]
  have hdiff : ∀ᵐ x ∂μ, ∀ z ∈ closedBall (0:ℂ) (r/2),
      HasDerivAt (F · x) (D z x) z := by
    refine ae_of_all _ fun x z _ => ?_
    simpa only [F,D,one_mul,mul_assoc] using
      (((hasDerivAt_id' z).mul_const (T x:ℂ)).cexp.const_mul (φ x))
  have hs := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds _ (half_pos hr)) (F := F) (F' := D)
    (he.mono fun _ h => h.1) h₀ hd hm hb hdiff
  simpa only [D,F,zero_mul,Complex.exp_zero,mul_one] using hs

end Strichartz.Free.Gauss
