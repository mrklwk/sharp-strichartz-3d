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
theorem certificate_7_0 : Certificate 7 0 := by decide +kernel
theorem certificate_7_1 : Certificate 7 1 := by decide +kernel
theorem certificate_7_2 : Certificate 7 2 := by decide +kernel
theorem certificate_7_3 : Certificate 7 3 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
