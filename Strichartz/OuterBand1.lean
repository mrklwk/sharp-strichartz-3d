module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan1
import all Strichartz.OuterPlan1

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band1 : Band := ⟨124/1000,101/1000,7163,3301,13702,266,1180000,1000000,4000000⟩
theorem hit1_176 : batch plan1 band1 176 16 = true := by decide +kernel
theorem hit1_192 : batch plan1 band1 192 16 = true := by decide +kernel
theorem hit1_208 : batch plan1 band1 208 16 = true := by decide +kernel
theorem hit1_224 : batch plan1 band1 224 16 = true := by decide +kernel
theorem hit1_240 : batch plan1 band1 240 16 = true := by decide +kernel
theorem hit1_256 : batch plan1 band1 256 10 = true := by decide +kernel
end Strichartz.Free.Stability.Hermite.Outer
