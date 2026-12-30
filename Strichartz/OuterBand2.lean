module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan2
import all Strichartz.OuterPlan2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band2 : Band := ⟨121/1000,121/1000,6397,8523,15721,184,1095000,1000000,4000000⟩

end Strichartz.Free.Stability.Hermite.Outer
