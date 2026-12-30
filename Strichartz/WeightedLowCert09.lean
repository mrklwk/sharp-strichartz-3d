module

public import Strichartz.WeightedLowData
import all Strichartz.WeightedLowData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Kernel-checked rational certificates. -/
namespace Strichartz.Projection.Schur.WeightedLow
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certificate_9_0 : Certificate 9 0 := by decide +kernel
theorem certificate_9_1 : Certificate 9 1 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
