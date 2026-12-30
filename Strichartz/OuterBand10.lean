module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan10
import all Strichartz.OuterPlan10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band10 : Band := ⟨168/1000,168/1000,4055,2607,8218,96,460000,0,1000000⟩

end Strichartz.Free.Stability.Hermite.Outer
