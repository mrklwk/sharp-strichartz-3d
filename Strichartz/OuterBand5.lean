module

public import Strichartz.OuterExact
import all Strichartz.OuterExact
public import Strichartz.OuterPlan5
import all Strichartz.OuterPlan5

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Outer
set_option maxHeartbeats 50000000

def band5 : Band := ⟨135/1000,108/1000,10632,0,16962,232,414000,0,1000000⟩
theorem hit5_148 : batch plan5 band5 148 16 = true := by decide +kernel
theorem hit5_164 : batch plan5 band5 164 16 = true := by decide +kernel
theorem hit5_180 : batch plan5 band5 180 16 = true := by decide +kernel
theorem hit5_196 : batch plan5 band5 196 16 = true := by decide +kernel
theorem hit5_212 : batch plan5 band5 212 16 = true := by decide +kernel
theorem hit5_228 : batch plan5 band5 228 4 = true := by decide +kernel
end Strichartz.Free.Stability.Hermite.Outer
