module

public import Strichartz.SharpXVIII
import all Strichartz.SharpXVIII
public import Strichartz.OuterFinish
import all Strichartz.OuterFinish

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The high-degree part of every planar row is unconditional. -/
namespace Strichartz.Free.Stability.Hermite

theorem table_of_low
    (ht : ∀ j : Fin 11, (row j.val).Tiny)
    (hm : ∀ j : Fin 11, (row j.val).Matrices) : Table := by
  apply table_of_finite_input full_frames
  intro j hj
  exact ⟨ht ⟨j,hj⟩,hm ⟨j,hj⟩,Outer.all_rows j hj⟩

end Strichartz.Free.Stability.Hermite
