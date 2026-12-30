module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Bounded spatial tests separated from zero on their support -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

structure SpaceCut (f : R3 → ℂ) : Prop where
  meas : Measurable f
  small : ∃ a : ℝ, 0 < a ∧ ∀ x, f x ≠ 0 → a ≤ ‖f x‖
  large : ∃ b : ℝ, 0 < b ∧ ∀ x, ‖f x‖ ≤ b
  finite : volume (Function.support f) < ⊤

end Strichartz.Free
