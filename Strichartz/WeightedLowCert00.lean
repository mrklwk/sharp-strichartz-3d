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
theorem certificate_0_0 : Certificate 0 0 := by decide +kernel
theorem certificate_0_1 : Certificate 0 1 := by decide +kernel
theorem certificate_0_2 : Certificate 0 2 := by decide +kernel
theorem certificate_0_3 : Certificate 0 3 := by decide +kernel
theorem certificate_0_4 : Certificate 0 4 := by decide +kernel
theorem certificate_0_5 : Certificate 0 5 := by decide +kernel
theorem certificate_0_6 : Certificate 0 6 := by decide +kernel
theorem certificate_0_7 : Certificate 0 7 := by decide +kernel
theorem certificate_0_8 : Certificate 0 8 := by decide +kernel
theorem certificate_0_9 : Certificate 0 9 := by decide +kernel
theorem certificate_0_10 : Certificate 0 10 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
