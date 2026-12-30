module

public import Strichartz.Finite31AnalyticCache015
import all Strichartz.Finite31AnalyticCache015

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN015
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c3 : List ℕ := [0x1,0x3,0x3,0x1]
theorem c3_checked : chooseTableCheck 3 c3=true := by decide +kernel
def c12 : List ℕ := [0x1,0xc,0x42,0xdc,0x1ef,0x318,0x39c,0x318,0x1ef,0xdc,0x42,0xc,0x1]
theorem c12_checked : chooseTableCheck 12 c12=true := by decide +kernel
theorem check_12_3 : cachedColumnCheck (row 10) 12 3 c12 c3 Cache015.coefficients Cache015.words=true := by decide +kernel
theorem rect_12_3 : (row 10).Rect 12 3 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 12 3 (by decide)
    c12 c3 Cache015.coefficients Cache015.words c12_checked c3_checked
    Cache015.coefficients_checked Cache015.words_checked check_12_3
end Strichartz.Med.Finite31.Row10ExtraN015
