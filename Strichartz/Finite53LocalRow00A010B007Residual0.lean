module

public import Strichartz.Finite53LocalRow00A010B007Setup
import all Strichartz.Finite53LocalRow00A010B007Setup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Local53.Row0_10_7
open Finset Free.Stability.Hermite Strichartz.Bareiss.Finite31 Strichartz.Bareiss.Finite46
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44 Strichartz.Med.Local50
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
theorem residual_0 : ∀ i : Y,H ⟨0,by decide⟩ i=(S:ℤ)*
      (if group i=⟨0,by decide⟩ then (extra i:ℤ) else 0)-
      integerOp 10 7 (field ⟨0,by decide⟩) i.1 i.2 := by
  decide +kernel

end Strichartz.Med.Local53.Row0_10_7
