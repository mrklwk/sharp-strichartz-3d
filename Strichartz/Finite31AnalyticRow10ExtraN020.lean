module

public import Strichartz.Finite31AnalyticCache020
import all Strichartz.Finite31AnalyticCache020

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN020
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c5 : List ℕ := [0x1,0x5,0xa,0xa,0x5,0x1]
theorem c5_checked : chooseTableCheck 5 c5=true := by decide +kernel
def c15 : List ℕ := [0x1,0xf,0x69,0x1c7,0x555,0xbbb,0x138d,0x1923,0x1923,0x138d,0xbbb,0x555,0x1c7,0x69,0xf,0x1]
theorem c15_checked : chooseTableCheck 15 c15=true := by decide +kernel
theorem check_15_5 : cachedColumnCheck (row 10) 15 5 c15 c5 Cache020.coefficients Cache020.words=true := by decide +kernel
theorem rect_15_5 : (row 10).Rect 15 5 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 15 5 (by decide)
    c15 c5 Cache020.coefficients Cache020.words c15_checked c5_checked
    Cache020.coefficients_checked Cache020.words_checked check_15_5
end Strichartz.Med.Finite31.Row10ExtraN020
