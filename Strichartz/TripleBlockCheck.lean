module

public import Strichartz.TripleBlock
import all Strichartz.TripleBlock

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.TripleBlock
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536
theorem check3 : check 3 = true := by decide +kernel
theorem check4 : check 4 = true := by decide +kernel
theorem check5 : check 5 = true := by decide +kernel
theorem check6 : check 6 = true := by decide +kernel
theorem check7 : check 7 = true := by decide +kernel
theorem check8 : check 8 = true := by decide +kernel
theorem check9 : check 9 = true := by decide +kernel
theorem check10 : check 10 = true := by decide +kernel
theorem check11 : check 11 = true := by decide +kernel
theorem check12 : check 12 = true := by decide +kernel
theorem check13 : check 13 = true := by decide +kernel
theorem check14 : check 14 = true := by decide +kernel
theorem check15 : check 15 = true := by decide +kernel
theorem check16 : check 16 = true := by decide +kernel
theorem check17 : check 17 = true := by decide +kernel
theorem check18 : check 18 = true := by decide +kernel

theorem checked (n : ℕ) (hn : 3 ≤ n) (hn' : n < 19) : check n = true := by
  interval_cases n
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18

end Strichartz.TripleBlock
