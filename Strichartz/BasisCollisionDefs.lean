module

public import Strichartz.BasisPair
import all Strichartz.BasisPair
public import Strichartz.HermiteFrame
import all Strichartz.HermiteFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Pair coefficients at fixed total Hermite index

The removed component is the sum of the orthogonal columns indexed by
the common difference excitation in the two circular coordinates.
-/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite
open ProductL2

def pairCoeff (e : Index → PlaneH) (F : PairH) (t i : Index) :=
  ⟪tensor (e i) (e (other t.1 t.2 i)), F⟫_ℂ

def removed (t : Index) (v : Index → ℂ) (i : Index) :=
  ∑ r ∈ cols t.1 t.2, (Z t.1 t.2 i r : ℂ) *
    ∑ j ∈ box t.1 t.2, (Z t.1 t.2 j r : ℂ) * v j

end Strichartz.Free.Stability.Hermite
