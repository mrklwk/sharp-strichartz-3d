module

public import Strichartz.Finite31AnalyticCache017
import all Strichartz.Finite31AnalyticCache017

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN017
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c4 : List ℕ := [0x1,0x4,0x6,0x4,0x1]
theorem c4_checked : chooseTableCheck 4 c4=true := by decide +kernel
def c13 : List ℕ := [0x1,0xd,0x4e,0x11e,0x2cb,0x507,0x6b4,0x6b4,0x507,0x2cb,0x11e,0x4e,0xd,0x1]
theorem c13_checked : chooseTableCheck 13 c13=true := by decide +kernel
theorem check_13_4 : cachedColumnCheck (row 10) 13 4 c13 c4 Cache017.coefficients Cache017.words=true := by decide +kernel
theorem rect_13_4 : (row 10).Rect 13 4 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 13 4 (by decide)
    c13 c4 Cache017.coefficients Cache017.words c13_checked c4_checked
    Cache017.coefficients_checked Cache017.words_checked check_13_4
end Strichartz.Med.Finite31.Row10ExtraN017
