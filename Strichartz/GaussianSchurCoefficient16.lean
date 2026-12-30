module

public import Strichartz.GaussianSchurCoefficientDefs
import all Strichartz.GaussianSchurCoefficientDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem coefficient_check_16 : (List.range 1).all (fun j => coefficientCheck (512+j)) = true := by decide +kernel
end Strichartz.GaussianMoments.SchurTree
