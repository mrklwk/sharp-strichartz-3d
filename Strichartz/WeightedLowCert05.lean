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
theorem certificate_5_0 : Certificate 5 0 := by decide +kernel
theorem certificate_5_1 : Certificate 5 1 := by decide +kernel
theorem certificate_5_2 : Certificate 5 2 := by decide +kernel
theorem certificate_5_3 : Certificate 5 3 := by decide +kernel
theorem certificate_5_4 : Certificate 5 4 := by decide +kernel
theorem certificate_5_5 : Certificate 5 5 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
