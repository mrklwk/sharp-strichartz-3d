module

public import Strichartz.BasisCollisionDefs
import all Strichartz.BasisCollisionDefs
public import Strichartz.BasisAngular
import all Strichartz.BasisAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Two independent changes from particle coordinates to sum and
difference coordinates, one in each circular variable. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite
open ProductL2

def W (t i k : Index) := R t.1 i.1 k.1 * R t.2 i.2 k.2

def pairColumn (e : Index → PlaneH) (t k : Index) :=
  ∑ i ∈ box t.1 t.2, (W t i k : ℂ) • tensor (e i) (e (other t.1 t.2 i))

end Strichartz.Free.Stability.Hermite
