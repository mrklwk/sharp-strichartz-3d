module

public import Strichartz.Finite31AnalyticCache039
import all Strichartz.Finite31AnalyticCache039

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN039
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c13 : List ℕ := [0x1,0xd,0x4e,0x11e,0x2cb,0x507,0x6b4,0x6b4,0x507,0x2cb,0x11e,0x4e,0xd,0x1]
theorem c13_checked : chooseTableCheck 13 c13=true := by decide +kernel
def c26 : List ℕ := [0x1,0x1a,0x145,0xa28,0x3a66,0x100f4,0x38356,0xa0988,0x17d6a3,0x2fad46,0x510cf7,0x75e450,0x935d64,0x9eb358,0x935d64,0x75e450,0x510cf7,0x2fad46,0x17d6a3,0xa0988,0x38356,0x100f4,0x3a66,0xa28,0x145,0x1a,0x1]
theorem c26_checked : chooseTableCheck 26 c26=true := by decide +kernel
theorem check_26_13 : cachedColumnCheck (row 10) 26 13 c26 c13 Cache039.coefficients Cache039.words=true := by decide +kernel
theorem rect_26_13 : (row 10).Rect 26 13 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 26 13 (by decide)
    c26 c13 Cache039.coefficients Cache039.words c26_checked c13_checked
    Cache039.coefficients_checked Cache039.words_checked check_26_13
end Strichartz.Med.Finite31.Row10ExtraN039
