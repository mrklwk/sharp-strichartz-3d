module

public import Strichartz.SliceFluxIntegral
import all Strichartz.SliceFluxIntegral
public import Strichartz.SliceFluxDerivative
import all Strichartz.SliceFluxDerivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Flux identity for an entire Fock overlap

The test function need only vanish below a positive threshold. There
is no growth or support restriction above that threshold. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Slice
open Projection.Model

variable {A : ℂ → ℂ} {χ : ℝ → ℝ} {a : ℝ}

theorem current_divergence (ha : Differentiable ℂ A) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) (z : ℂ) :
    divergence (current A χ) z =
      2*(deriv χ (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖^2-χ (overlap A z)) := by
  unfold divergence
  erw [current_deriv ha hc hp h₀,current_deriv ha hc hp h₀]
  exact divergence_identity (score A z) (deriv (deriv A / A) z) _ _ _

theorem cutoff_integrable (ha : Differentiable ℂ A)
    (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z}) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) :
    Integrable (fun z => χ (overlap A z)) :=
  (hc.comp (smooth_overlap ha)).continuous.integrable_of_hasCompactSupport (cutoff_compact hk hp h₀)

theorem flux_balance (ha : Differentiable ℂ A)
    (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z}) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) :
    Integrable (fun z => deriv χ (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖^2) ∧
    (∫ z, χ (overlap A z)) =
      ∫ z, deriv χ (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖^2 := by
  obtain ⟨hi,he⟩ := divergence_integral (current_smooth ha hc hp h₀) (current_compact hk hp h₀)
  have hg := cutoff_integrable ha hk hc hp h₀
  have eq : (fun z => deriv χ (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖^2) =
      (fun z => χ (overlap A z) + divergence (current A χ) z / 2) := by
    ext z
    rw [current_divergence ha hc hp h₀]
    ring
  rw [eq]
  refine ⟨hg.add (hi.div_const 2),?_⟩
  rw [integral_add hg (hi.div_const 2),integral_div,he,zero_div,add_zero]

theorem flux (ha : Differentiable ℂ A)
    (hk : ∀ x, 0 < x → IsCompact {z | x ≤ overlap A z}) (hc : ContDiff ℝ 1 χ)
    (hp : 0 < a) (h₀ : ∀ x, x ≤ a → χ x = 0) :
    (∫ z, χ (overlap A z)) =
      ∫ z, deriv χ (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖^2 :=
  (flux_balance ha hk hc hp h₀).2

end Strichartz.Slice
