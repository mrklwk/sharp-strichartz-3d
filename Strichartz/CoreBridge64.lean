module

public import Strichartz.LocalScalarInteger55
import all Strichartz.LocalScalarInteger55
public import Strichartz.Core64
import all Strichartz.Core64

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.CoreBridge64
open Finset

theorem sum_fin_total (n : Nat) (f : Nat → Int) :
    (∑ i : Fin n, f i) = Core64.total n f := by
  change (∑ i : Fin n, f i) = Strichartz.Free.Stability.Hermite.Medium.total n f
  rw [Strichartz.Free.Stability.Hermite.Medium.total_eq]
  exact Fin.sum_univ_eq_sum_range f n

end Strichartz.CoreBridge64
