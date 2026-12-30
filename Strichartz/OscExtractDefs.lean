module

public import Strichartz.OrbitAction
import all Strichartz.OrbitAction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The coefficient of the coupled four-parameter Gaussian kernel. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates

def extract (q r : ℂ) (i j k l : ℕ) : ℂ :=
  (↑√((i.factorial:ℝ)*j.factorial*k.factorial*l.factorial):ℂ) *
    ∑ h ∈ range (min i j + 1), ∑ g ∈ range (min k l + 1),
      if i-h = k-g ∧ j-h = l-g then
        ((-q*conj r)^h / h.factorial) * ((-q*r)^g / g.factorial) *
          ((1-q)^((i-h)+(j-h)) / ((↑(i-h).factorial:ℂ) * ↑(j-h).factorial))
      else 0

end Strichartz.Free.Gauss.Signed.Coordinates
