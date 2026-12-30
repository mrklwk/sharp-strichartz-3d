module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan3
import all Strichartz.OuterPlan3

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band3 : Band := ⟨141/1000,141/1000,4698,5334,10967,136,1075000,1000000,4000000⟩

end Strichartz.Free.Stability.Hermite.Outer
