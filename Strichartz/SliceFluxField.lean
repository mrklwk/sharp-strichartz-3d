module

public import Strichartz.SliceFluxGradient
import all Strichartz.SliceFluxGradient

import all Mathlib.Basic.Complex.Basic
import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The cutoff removes the singularities of the logarithmic derivative.
Both the cutoff and the field have compact support by positive superlevel
compactness. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
open Projection.Model

variable {A : ℂ → ℂ} {χ : ℝ → ℝ} {a : ℝ}

def score (A : ℂ → ℂ) (z : ℂ) := deriv A z / A z - conj z

def current (A : ℂ → ℂ) (χ : ℝ → ℝ) (z : ℂ) := χ (overlap A z) • score A z

theorem cutoff_compact (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z})
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) :
    HasCompactSupport (fun z => χ (overlap A z)) := by
  apply HasCompactSupport.intro (hk a hp)
  exact fun z hz => h₀ _ (le_of_not_ge hz)

theorem current_compact (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z})
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) :
    HasCompactSupport (current A χ) := by
  apply HasCompactSupport.intro (hk a hp)
  intro z hz
  rw [current,h₀ _ (le_of_not_ge hz)]
  exact zero_smul ℝ _

theorem current_local (ha : Differentiable ℂ A) (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0)
    {z : ℂ} (hz : A z = 0) :
    current A χ =ᶠ[𝓝 z] Function.const ℂ 0 := by
  have h : overlap A z < a := by simpa [overlap,hz]
  filter_upwards [((smooth_overlap ha).continuous.continuousAt.eventually
    (gt_mem_nhds h))] with w hw
  exact (congrArg (fun t : ℝ => t • score A w) (h₀ _ (le_of_lt hw))).trans (zero_smul ℝ _)

theorem score_diff (ha : Differentiable ℂ A) {z : ℂ} (hz : A z ≠ 0) :
    ContDiffAt ℝ 1 (score A) z := by
  have hd : Differentiable ℂ (deriv A) := fun w => (ha.analyticAt w).deriv.differentiableAt
  have h : ContDiffAt ℝ 1 (fun x => deriv A x * (A x)⁻¹ - conj x) z :=
    ((realSmooth hd).contDiffAt.mul ((realSmooth ha).contDiffAt.inv hz)).sub
      Complex.conjCLE.contDiff.contDiffAt
  have he : score A = fun x => deriv A x * (A x)⁻¹ - conj x := by
    funext x
    exact congrArg (fun v : ℂ => v-conj x) (div_eq_mul_inv (deriv A x) (A x))
  rw [he]
  exact h

theorem current_smooth (ha : Differentiable ℂ A) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) : ContDiff ℝ 1 (current A χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : A z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (current_local ha hp h₀ h)
  exact (hc.comp (smooth_overlap ha)).contDiffAt.smul (score_diff ha h)

end Strichartz.Slice
