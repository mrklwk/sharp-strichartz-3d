module

public import Strichartz.TinyTable
import all Strichartz.TinyTable
public import Strichartz.TinyCache
import all Strichartz.TinyCache

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! An evaluator for the same 120 tests per row. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def cachedAt (j a b : ℕ) :=
  Bareiss.cachedQ (pivots a b) ((data j).matrix (row j) a b)

def cached (j : ℕ) : Bool :=
  decide (∀ t ∈ Row.small, cachedAt j t.1 t.2 = true)

theorem cached_eq (j : ℕ) : cached j = test j := by
  apply Bool.eq_iff_iff.mpr
  simp only [cached,test,decide_eq_true_eq,cachedAt,Data.test,Bareiss.cachedQ_eq]

end Strichartz.Free.Stability.Hermite.Squares
