module

public import Strichartz.Finite37StoreCRows
import all Strichartz.Finite37StoreCRows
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

theorem storeCRows_bounded : storeCRows.bounded 18=true := by decide +kernel

theorem storeCRows_matrix (m : ℕ) (r : Row) (a b : ℕ) :
    storeCRows.matrix 18 m r a b = (Squares.decoded storeC 18 m).matrix r a b := by
  rw [Rows.matrix_eq _ _ _ storeCRows_bounded,storeCRows_decoded]

#print axioms storeCRows_matrix
end Strichartz.Free.Stability.Hermite.Squares.Finite31
