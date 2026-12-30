module

public import Strichartz.Finite31AnalyticCache016
import all Strichartz.Finite31AnalyticCache016

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN016
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c3 : List ℕ := [0x1,0x3,0x3,0x1]
theorem c3_checked : chooseTableCheck 3 c3=true := by decide +kernel
def c13 : List ℕ := [0x1,0xd,0x4e,0x11e,0x2cb,0x507,0x6b4,0x6b4,0x507,0x2cb,0x11e,0x4e,0xd,0x1]
theorem c13_checked : chooseTableCheck 13 c13=true := by decide +kernel
theorem check_13_3 : cachedColumnCheck (row 10) 13 3 c13 c3 Cache016.coefficients Cache016.words=true := by decide +kernel
theorem rect_13_3 : (row 10).Rect 13 3 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 13 3 (by decide)
    c13 c3 Cache016.coefficients Cache016.words c13_checked c3_checked
    Cache016.coefficients_checked Cache016.words_checked check_13_3
end Strichartz.Med.Finite31.Row10ExtraN016
