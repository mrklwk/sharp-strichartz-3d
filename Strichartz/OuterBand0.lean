module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan0
import all Strichartz.OuterPlan0

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band0 : Band := ⟨114/1000,93/1000,7725,4336,15262,312,1230000,1210000,4410000⟩
theorem hit0_208 : batch plan0 band0 208 16 = true := by decide +kernel
theorem hit0_224 : batch plan0 band0 224 16 = true := by decide +kernel
theorem hit0_240 : batch plan0 band0 240 16 = true := by decide +kernel
theorem hit0_256 : batch plan0 band0 256 16 = true := by decide +kernel
theorem hit0_272 : batch plan0 band0 272 16 = true := by decide +kernel
theorem hit0_288 : batch plan0 band0 288 16 = true := by decide +kernel
theorem hit0_304 : batch plan0 band0 304 8 = true := by decide +kernel
end Strichartz.Free.Stability.Hermite.Outer
