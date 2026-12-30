module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalized spatial powers on the plane and line -/
noncomputable section
open Real
namespace Strichartz.Space
variable {α β : Type*}

def plane (u : α → ℂ) (x : α) := 2 * π * ‖u x‖^2
def line (v : β → ℂ) (y : β) := π * √3 * ‖v y‖^4
def gaussDen := π⁻¹ * (3/5:ℝ)^(3/2:ℝ)

end Strichartz.Space
