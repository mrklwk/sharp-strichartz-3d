module

public import Strichartz.TinyA
import all Strichartz.TinyA
public import Strichartz.TinyB
import all Strichartz.TinyB
public import Strichartz.TinyC
import all Strichartz.TinyC

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Numerical Gram factors in the eleven planar rows. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def data : ℕ → Data
  | 0 => decoded storeA 32 1000
  | 1 => decoded storeA 32 980
  | 2 => decoded storeA 32 850
  | 3 => decoded storeA 32 670
  | 4 => decoded storeA 32 500
  | 5 => decoded storeB 24 700
  | 6 => decoded storeB 24 960
  | 7 => decoded storeC 18 700
  | 8 => decoded storeC 18 840
  | 9 => decoded storeC 18 950
  | _ => decoded storeC 18 900

def test (j : ℕ) :=
  decide (∀ t ∈ Row.small, (data j).test (row j) t.1 t.2 = true)

end Strichartz.Free.Stability.Hermite.Squares
