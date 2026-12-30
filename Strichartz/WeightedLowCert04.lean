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
theorem certificate_4_0 : Certificate 4 0 := by decide +kernel
theorem certificate_4_1 : Certificate 4 1 := by decide +kernel
theorem certificate_4_2 : Certificate 4 2 := by decide +kernel
theorem certificate_4_3 : Certificate 4 3 := by decide +kernel
theorem certificate_4_4 : Certificate 4 4 := by decide +kernel
theorem certificate_4_5 : Certificate 4 5 := by decide +kernel
theorem certificate_4_6 : Certificate 4 6 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
