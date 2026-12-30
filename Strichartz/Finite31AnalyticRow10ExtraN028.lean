module

public import Strichartz.Finite31AnalyticCache028
import all Strichartz.Finite31AnalyticCache028

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN028
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c8 : List ℕ := [0x1,0x8,0x1c,0x38,0x46,0x38,0x1c,0x8,0x1]
theorem c8_checked : chooseTableCheck 8 c8=true := by decide +kernel
def c20 : List ℕ := [0x1,0x14,0xbe,0x474,0x12ed,0x3c90,0x9768,0x12ed0,0x1ec12,0x29018,0x2d1b4,0x29018,0x1ec12,0x12ed0,0x9768,0x3c90,0x12ed,0x474,0xbe,0x14,0x1]
theorem c20_checked : chooseTableCheck 20 c20=true := by decide +kernel
theorem check_20_8 : cachedColumnCheck (row 10) 20 8 c20 c8 Cache028.coefficients Cache028.words=true := by decide +kernel
theorem rect_20_8 : (row 10).Rect 20 8 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 20 8 (by decide)
    c20 c8 Cache028.coefficients Cache028.words c20_checked c8_checked
    Cache028.coefficients_checked Cache028.words_checked check_20_8
end Strichartz.Med.Finite31.Row10ExtraN028
