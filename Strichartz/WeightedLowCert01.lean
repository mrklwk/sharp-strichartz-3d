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
theorem certificate_1_0 : Certificate 1 0 := by decide +kernel
theorem certificate_1_1 : Certificate 1 1 := by decide +kernel
theorem certificate_1_2 : Certificate 1 2 := by decide +kernel
theorem certificate_1_3 : Certificate 1 3 := by decide +kernel
theorem certificate_1_4 : Certificate 1 4 := by decide +kernel
theorem certificate_1_5 : Certificate 1 5 := by decide +kernel
theorem certificate_1_6 : Certificate 1 6 := by decide +kernel
theorem certificate_1_7 : Certificate 1 7 := by decide +kernel
theorem certificate_1_8 : Certificate 1 8 := by decide +kernel
theorem certificate_1_9 : Certificate 1 9 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
