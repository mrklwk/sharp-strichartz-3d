module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan4
import all Strichartz.OuterPlan4

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band4 : Band := ⟨153/1000,153/1000,4233,2013,8136,116,1075000,1000000,4000000⟩

end Strichartz.Free.Stability.Hermite.Outer
