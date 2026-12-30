module

public import Strichartz.SpaceControl
import all Strichartz.SpaceControl
public import Strichartz.SpaceInterp
import all Strichartz.SpaceInterp
public import Strichartz.TimeHLS
import all Strichartz.TimeHLS
public import Strichartz.TTDual
import all Strichartz.TTDual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # TT* for the actual free propagator -/
namespace Strichartz.Free

theorem free_space_control : SpaceControl := SpaceKernel.space_of_interp @space_interp

theorem free_dual_control : DualControl := dual_of_controls free_space_control time_hls

end Strichartz.Free
