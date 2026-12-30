module

public import Strichartz.GaussianSchurTreeCheck
import all Strichartz.GaussianSchurTreeCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Exact integer certificate for compact parameter 464/100. -/
theorem point_464 : roundedEndpoint 464 = true := by decide +kernel
end Strichartz.GaussianMoments.SchurTree
