module

public import Strichartz.SixPolyMon
import all Strichartz.SixPolyMon
public import Strichartz.SixCoordinates
import all Strichartz.SixCoordinates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The candidate conditional moment of one slot in k planes. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

def momentPoly (k a b : ℕ) (u : ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ range (min a b+1), (a.choose j:ℂ)*(b.choose j:ℂ)*u^(a-j)*conj u^(b-j)*
    (((k:ℂ)-1)/k)^j*((2*(s:ℂ))^j / (↑((k-2+j).choose j):ℂ))

def slotPoly (k a b : ℕ) (M : Phase) :=
  momentPoly k a b (zeta M.ofLp.1 / k) (coord k M).2

end Strichartz.Free.Stability.Six
