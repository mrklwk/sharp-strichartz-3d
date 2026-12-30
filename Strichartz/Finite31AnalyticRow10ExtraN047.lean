module

public import Strichartz.Finite31AnalyticCache047
import all Strichartz.Finite31AnalyticCache047

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN047
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c17 : List ℕ := [0x1,0x11,0x88,0x2a8,0x94c,0x182c,0x3058,0x4bf8,0x5ef6,0x5ef6,0x4bf8,0x3058,0x182c,0x94c,0x2a8,0x88,0x11,0x1]
theorem c17_checked : chooseTableCheck 17 c17=true := by decide +kernel
def c30 : List ℕ := [0x1,0x1e,0x1b3,0xfdc,0x6b0d,0x22caa,0x90f6f,0x1f1058,0x594efd,0xda4f4e,0x1ca7357,0x3418be4,0x527c829,0x72363ea,0x8aaf953,0x93ee7d0,0x8aaf953,0x72363ea,0x527c829,0x3418be4,0x1ca7357,0xda4f4e,0x594efd,0x1f1058,0x90f6f,0x22caa,0x6b0d,0xfdc,0x1b3,0x1e,0x1]
theorem c30_checked : chooseTableCheck 30 c30=true := by decide +kernel
theorem check_30_17 : cachedColumnCheck (row 10) 30 17 c30 c17 Cache047.coefficients Cache047.words=true := by decide +kernel
theorem rect_30_17 : (row 10).Rect 30 17 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 30 17 (by decide)
    c30 c17 Cache047.coefficients Cache047.words c30_checked c17_checked
    Cache047.coefficients_checked Cache047.words_checked check_30_17
end Strichartz.Med.Finite31.Row10ExtraN047
