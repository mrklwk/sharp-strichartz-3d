module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan7
import all Strichartz.OuterPlan7

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band7 : Band := ⟨168/1000,168/1000,5202,0,6951,96,438000,0,1000000⟩

end Strichartz.Free.Stability.Hermite.Outer
