module

public import Strichartz.MedProfile
import all Strichartz.MedProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Verification of all eleven local weight profiles. -/
namespace Strichartz.Free.Stability.Hermite.Row

set_option maxHeartbeats 6000000 in
theorem profile_all (j : ℕ) (hj : j < 11) : (row j).profile = true := by
  interval_cases j <;> decide +kernel

end Strichartz.Free.Stability.Hermite.Row
