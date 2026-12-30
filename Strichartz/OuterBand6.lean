module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan6
import all Strichartz.OuterPlan6

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band6 : Band := ⟨161/1000,161/1000,4250,3660,9193,104,425000,0,1000000⟩

end Strichartz.Free.Stability.Hermite.Outer
