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
theorem certificate_2_0 : Certificate 2 0 := by decide +kernel
theorem certificate_2_1 : Certificate 2 1 := by decide +kernel
theorem certificate_2_2 : Certificate 2 2 := by decide +kernel
theorem certificate_2_3 : Certificate 2 3 := by decide +kernel
theorem certificate_2_4 : Certificate 2 4 := by decide +kernel
theorem certificate_2_5 : Certificate 2 5 := by decide +kernel
theorem certificate_2_6 : Certificate 2 6 := by decide +kernel
theorem certificate_2_7 : Certificate 2 7 := by decide +kernel
theorem certificate_2_8 : Certificate 2 8 := by decide +kernel
end Strichartz.Projection.Schur.WeightedLow
