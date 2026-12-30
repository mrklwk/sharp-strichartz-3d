module

public import Strichartz.GaussianSchurWeightDefs
import all Strichartz.GaussianSchurWeightDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem weight_check_17 : (List.range 8).all (fun j => weightCheck (136+j)) = true := by decide +kernel
end Strichartz.GaussianMoments.SchurTree
