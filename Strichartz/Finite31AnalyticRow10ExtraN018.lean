module

public import Strichartz.Finite31AnalyticCache018
import all Strichartz.Finite31AnalyticCache018

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN018
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c4 : List ℕ := [0x1,0x4,0x6,0x4,0x1]
theorem c4_checked : chooseTableCheck 4 c4=true := by decide +kernel
def c14 : List ℕ := [0x1,0xe,0x5b,0x16c,0x3e9,0x7d2,0xbbb,0xd68,0xbbb,0x7d2,0x3e9,0x16c,0x5b,0xe,0x1]
theorem c14_checked : chooseTableCheck 14 c14=true := by decide +kernel
theorem check_14_4 : cachedColumnCheck (row 10) 14 4 c14 c4 Cache018.coefficients Cache018.words=true := by decide +kernel
theorem rect_14_4 : (row 10).Rect 14 4 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 14 4 (by decide)
    c14 c4 Cache018.coefficients Cache018.words c14_checked c4_checked
    Cache018.coefficients_checked Cache018.words_checked check_14_4
end Strichartz.Med.Finite31.Row10ExtraN018
