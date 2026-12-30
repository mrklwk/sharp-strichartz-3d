module

public import Strichartz.LineFockCompact
import all Strichartz.LineFockCompact
public import Strichartz.SliceCutoff
import all Strichartz.SliceCutoff
public import Strichartz.SliceFluxGradient
import all Strichartz.SliceFluxGradient
public import Mathlib.Algebra.QuadraticDiscriminant
import all Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import all Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Weighted Cauchy–Schwarz on a level shell of the Fock overlap. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
open Projection.Model

theorem weighted_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w f : Ω → ℝ}
    (hw : ∀ z, 0 ≤ w z) (h₀ : Integrable w μ)
    (h₁ : Integrable (fun z => w z * f z) μ)
    (h₂ : Integrable (fun z => w z * (f z)^2) μ) :
    (∫ z, w z * f z ∂μ)^2 ≤ (∫ z, w z * (f z)^2 ∂μ) * (∫ z, w z ∂μ) := by
  have h : discrim (∫ z, w z ∂μ) (-2 * (∫ z, w z * f z ∂μ))
      (∫ z, w z * (f z)^2 ∂μ) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have hpos (z : Ω) : 0 ≤ (w z * (t*t) + -2 * (w z * f z) * t) + w z * (f z)^2 := by
      linarith only [mul_nonneg (hw z) (sq_nonneg (t-f z))]
    have hi := integral_nonneg (μ := μ) (f := fun z => (w z * (t*t) + -2 * (w z * f z) * t) + w z * (f z)^2) hpos
    have hu := h₀.mul_const (t*t)
    have hv := (h₁.const_mul (-2)).mul_const t
    erw [integral_add (hu.add hv) h₂,integral_add hu hv,
      integral_mul_const,integral_mul_const,integral_const_mul] at hi
    exact hi
  unfold discrim at h
  linarith only [h]

variable {A : ℂ → ℂ} {a b : ℝ}
    (hA : Differentiable ℂ A) (hk : ∀ x : ℝ, 0 < x → IsCompact {z | x ≤ overlap A z})
    (ha : 0 < a) (hab : a < b)

include hA in
theorem quotient_continuousAt {z : ℂ} (hz : 0 < overlap A z) :
    ContinuousAt (fun w => ‖deriv A w / A w - conj w‖) z := by
  have hne : A z ≠ 0 := fun h => by simp [overlap,h] at hz
  exact ((((show ContDiff ℂ 1 A from hA.contDiff).continuous_deriv le_rfl).continuousAt.div hA.continuous.continuousAt
    hne).sub (by fun_prop : ContinuousAt (fun w : ℂ => conj w) z)).norm

include hA hk ha hab

set_option linter.unusedSectionVars false in
theorem shell_integrable {f : ℂ → ℝ}
    (hf : ∀ z, 0 < overlap A z → ContinuousAt f z) :
    Integrable (fun z => deriv (cutoff a b) (overlap A z) * f z) := by
  have hu := (smooth_overlap hA).continuous
  have hd := ((cutoff_contDiff a b).continuous_deriv le_rfl).comp hu
  have hz (z : ℂ) (hz : overlap A z < a) : deriv (cutoff a b) (overlap A z) * f z = 0 := by
    rw [cutoff_deriv_zero (fun h => hz.not_ge h.1.le),zero_mul]
  have hc : Continuous (fun z => deriv (cutoff a b) (overlap A z) * f z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases lt_or_ge (overlap A z) a with h|h
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hu.continuousAt.eventually (gt_mem_nhds h)] with w hw
      exact hz w hw
    · exact hd.continuousAt.mul (hf z (ha.trans_le h))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hk a ha)
    fun z h => hz z (lt_of_not_ge h))

theorem cutoff_int_deriv :
    Integrable (fun z => deriv (cutoff a b) (overlap A z)) := by
  simpa using shell_integrable hA hk ha hab (f := fun _ => 1) (fun _ _ => continuousAt_const)

theorem cutoff_int_mass :
    Integrable (fun z => deriv (cutoff a b) (overlap A z) * overlap A z) :=
  shell_integrable hA hk ha hab (fun _ _ => (smooth_overlap hA).continuous.continuousAt)

theorem cutoff_int_first :
    Integrable (fun z => deriv (cutoff a b) (overlap A z) * overlap A z *
      ‖deriv A z / A z - conj z‖) := by
  simp only [mul_assoc]
  exact shell_integrable hA hk ha hab (fun z hz =>
    (smooth_overlap hA).continuous.continuousAt.mul (quotient_continuousAt hA hz))

theorem cutoff_int_second :
    Integrable (fun z => deriv (cutoff a b) (overlap A z) * overlap A z *
      ‖deriv A z / A z - conj z‖^2) := by
  simp only [mul_assoc]
  exact shell_integrable hA hk ha hab (fun z hz =>
    (smooth_overlap hA).continuous.continuousAt.mul ((quotient_continuousAt hA hz).pow 2))

theorem cutoff_cs :
    (∫ z, deriv (cutoff a b) (overlap A z) * overlap A z *
      ‖deriv A z / A z - conj z‖)^2 ≤
    (∫ z, deriv (cutoff a b) (overlap A z) * overlap A z *
      ‖deriv A z / A z - conj z‖^2) * (b * ∫ z, deriv (cutoff a b) (overlap A z)) := by
  have hn (z : ℂ) : 0 ≤ deriv (cutoff a b) (overlap A z) * overlap A z :=
    mul_nonneg (cutoff_deriv_nonneg hab _) (overlap_pos _ _)
  refine (weighted_cs (f := fun z => ‖deriv A z / A z - conj z‖) hn
    (cutoff_int_mass hA hk ha hab) (cutoff_int_first hA hk ha hab)
    (cutoff_int_second hA hk ha hab)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun z => mul_nonneg (hn z) (sq_nonneg _)))
  rw [← integral_const_mul]
  apply integral_mono (cutoff_int_mass hA hk ha hab) ((cutoff_int_deriv hA hk ha hab).const_mul b)
  intro z
  dsimp only
  rw [mul_comm b]
  by_cases hz : overlap A z ∈ Ioo a b
  · exact mul_le_mul_of_nonneg_left hz.2.le (cutoff_deriv_nonneg hab _)
  · rw [cutoff_deriv_zero hz,zero_mul,zero_mul]

end Strichartz.Slice
