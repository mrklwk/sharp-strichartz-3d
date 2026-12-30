module

public import Strichartz.BasisBeam
import all Strichartz.BasisBeam
public import Strichartz.HermiteRotation
import all Strichartz.HermiteRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Factorial-normalized monomials for the coherent Hermite coefficients. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite

def mon (x : ℂ) (i : ℕ) := x^i / (↑(Real.sqrt (i.factorial:ℝ)):ℂ)

end Strichartz.Free.Stability.Hermite
