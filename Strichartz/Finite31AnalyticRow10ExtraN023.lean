module

public import Strichartz.Finite31AnalyticCache023
import all Strichartz.Finite31AnalyticCache023

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN023
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c6 : List ℕ := [0x1,0x6,0xf,0x14,0xf,0x6,0x1]
theorem c6_checked : chooseTableCheck 6 c6=true := by decide +kernel
def c17 : List ℕ := [0x1,0x11,0x88,0x2a8,0x94c,0x182c,0x3058,0x4bf8,0x5ef6,0x5ef6,0x4bf8,0x3058,0x182c,0x94c,0x2a8,0x88,0x11,0x1]
theorem c17_checked : chooseTableCheck 17 c17=true := by decide +kernel
theorem check_17_6 : cachedColumnCheck (row 10) 17 6 c17 c6 Cache023.coefficients Cache023.words=true := by decide +kernel
theorem rect_17_6 : (row 10).Rect 17 6 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 17 6 (by decide)
    c17 c6 Cache023.coefficients Cache023.words c17_checked c6_checked
    Cache023.coefficients_checked Cache023.words_checked check_17_6
end Strichartz.Med.Finite31.Row10ExtraN023
