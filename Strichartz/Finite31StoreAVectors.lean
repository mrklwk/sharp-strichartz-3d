module

public import Strichartz.Finite31StoreARows
import all Strichartz.Finite31StoreARows
public import Strichartz.Finite31VectorDots
import all Strichartz.Finite31VectorDots

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Squares.Finite31
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem storeARows_bounded : storeARows.bounded 32=true := by decide +kernel

theorem storeARows_matrix (m : ℕ) (r : Row) (a b : ℕ) :
    storeARows.matrix 32 m r a b = (Squares.decoded storeA 32 m).matrix r a b := by
  rw [Rows.matrix_eq _ _ _ storeARows_bounded,storeARows_decoded]

#print axioms storeARows_matrix
end Strichartz.Free.Stability.Hermite.Squares.Finite31
