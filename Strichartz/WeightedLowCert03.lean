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
theorem certificate_3_0 : Certificate 3 0 := by decide +kernel
theorem certificate_3_1 : Certificate 3 1 := by decide +kernel
theorem certificate_3_2 : Certificate 3 2 := by decide +kernel
theorem certificate_3_3 : Certificate 3 3 := by decide +kernel
theorem certificate_3_4 : Certificate 3 4 := by decide +kernel
theorem certificate_3_5 : Certificate 3 5 := by decide +kernel
theorem certificate_3_6 : Certificate 3 6 := by decide +kernel
theorem certificate_3_7 : Certificate 3 7 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
