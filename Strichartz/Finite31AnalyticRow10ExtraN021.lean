module

public import Strichartz.Finite31AnalyticCache021
import all Strichartz.Finite31AnalyticCache021

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN021
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c5 : List ℕ := [0x1,0x5,0xa,0xa,0x5,0x1]
theorem c5_checked : chooseTableCheck 5 c5=true := by decide +kernel
def c16 : List ℕ := [0x1,0x10,0x78,0x230,0x71c,0x1110,0x1f48,0x2cb0,0x3246,0x2cb0,0x1f48,0x1110,0x71c,0x230,0x78,0x10,0x1]
theorem c16_checked : chooseTableCheck 16 c16=true := by decide +kernel
theorem check_16_5 : cachedColumnCheck (row 10) 16 5 c16 c5 Cache021.coefficients Cache021.words=true := by decide +kernel
theorem rect_16_5 : (row 10).Rect 16 5 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 16 5 (by decide)
    c16 c5 Cache021.coefficients Cache021.words c16_checked c5_checked
    Cache021.coefficients_checked Cache021.words_checked check_16_5
end Strichartz.Med.Finite31.Row10ExtraN021
