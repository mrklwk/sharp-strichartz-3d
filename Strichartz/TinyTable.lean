module

public import Strichartz.TinyFactors
import all Strichartz.TinyFactors

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The linear column and scalar mass term in each of the eleven rows
are verified here. What remains is a single Boolean per row, checking the
rational positive forms on unordered pairs at total degrees up to 14. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem boundary (j : ℕ) (hj : j < 11) : (data j).boundary (row j) = true := by
  interval_cases j <;> decide +kernel

theorem tiny (j : Fin 11) (h : test j.val = true) : (row j.val).Tiny := by
  apply (data j.val).tiny
  rw [Data.check,Bool.and_eq_true]
  exact ⟨boundary j.val j.isLt,h⟩

end Strichartz.Free.Stability.Hermite.Squares
