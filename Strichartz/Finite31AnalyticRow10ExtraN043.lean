module

public import Strichartz.Finite31AnalyticCache043
import all Strichartz.Finite31AnalyticCache043

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN043
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c15 : List ℕ := [0x1,0xf,0x69,0x1c7,0x555,0xbbb,0x138d,0x1923,0x1923,0x138d,0xbbb,0x555,0x1c7,0x69,0xf,0x1]
theorem c15_checked : chooseTableCheck 15 c15=true := by decide +kernel
def c28 : List ℕ := [0x1,0x1c,0x17a,0xccc,0x4ffb,0x17fe8,0x5bfa4,0x121128,0x2f6d09,0x696414,0xc83e26,0x147ab84,0x1d032fb,0x23b5270,0x2642178,0x23b5270,0x1d032fb,0x147ab84,0xc83e26,0x696414,0x2f6d09,0x121128,0x5bfa4,0x17fe8,0x4ffb,0xccc,0x17a,0x1c,0x1]
theorem c28_checked : chooseTableCheck 28 c28=true := by decide +kernel
theorem check_28_15 : cachedColumnCheck (row 10) 28 15 c28 c15 Cache043.coefficients Cache043.words=true := by decide +kernel
theorem rect_28_15 : (row 10).Rect 28 15 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 28 15 (by decide)
    c28 c15 Cache043.coefficients Cache043.words c28_checked c15_checked
    Cache043.coefficients_checked Cache043.words_checked check_28_15
end Strichartz.Med.Finite31.Row10ExtraN043
