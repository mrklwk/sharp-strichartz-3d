module

public import Strichartz.SpaceCut
import all Strichartz.SpaceCut
public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup
public import Strichartz.SpacetimeVersion
import all Strichartz.SpacetimeVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The test functions and two estimates for TT* -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free

def rep (f : H) : ℝ × R3 → ℂ :=
  (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose

structure TimeCut (g : ℝ × R3 → ℂ) : Prop where
  meas : Measurable g
  small : ∃ a : ℝ, 0 < a ∧ ∀ z, g z ≠ 0 → a ≤ ‖g z‖
  large : ∃ b : ℝ, 0 < b ∧ ∀ z, ‖g z‖ ≤ b
  box : ∃ r : ℝ, 0 < r ∧ ∀ z, g z ≠ 0 → ‖z‖ ≤ r

def SpaceControl : Prop :=
  ∀ (r : ℝ), r ≠ 0 → ∀ (f g : H) (u v : R3 → ℂ),
    SpaceCut u → SpaceCut v → ⇑f =ᵐ[volume] u → ⇑g =ᵐ[volume] v →
      ‖⟪f,flow r g⟫_ℂ‖ ≤
        (∫ x, ‖u x‖^(10/7:ℝ))^(7/10:ℝ) * (∫ x, ‖v x‖^(10/7:ℝ))^(7/10:ℝ) *
        |r|^(-(3/5):ℝ)

def TimeControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ → ℝ, Measurable B → (∀ t, 0 ≤ B t) →
    Integrable B → (∫ t, B t) ≤ 1 → ∀ K : ℝ × ℝ → ℝ, Integrable K (volume.prod volume) →
    (∀ᵐ z ∂volume.prod volume, K z ≤ (B z.1)^(7/10:ℝ) * (B z.2)^(7/10:ℝ) *
      |z.1-z.2|^(-(3/5):ℝ)) → (∫ z, K z ∂volume.prod volume) ≤ C

def DualControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : H) (g : ℝ × R3 → ℂ), TimeCut g →
    (∫ z, ‖g z‖^(10/7:ℝ)) ≤ 1 →
    ‖∫ z, star (g z) * rep f z‖ ≤ C * ‖f‖

end Strichartz.Free
