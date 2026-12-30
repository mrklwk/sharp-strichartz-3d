module

public import Strichartz.Finite31AnalyticCache046
import all Strichartz.Finite31AnalyticCache046

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN046
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c16 : List ℕ := [0x1,0x10,0x78,0x230,0x71c,0x1110,0x1f48,0x2cb0,0x3246,0x2cb0,0x1f48,0x1110,0x71c,0x230,0x78,0x10,0x1]
theorem c16_checked : chooseTableCheck 16 c16=true := by decide +kernel
def c30 : List ℕ := [0x1,0x1e,0x1b3,0xfdc,0x6b0d,0x22caa,0x90f6f,0x1f1058,0x594efd,0xda4f4e,0x1ca7357,0x3418be4,0x527c829,0x72363ea,0x8aaf953,0x93ee7d0,0x8aaf953,0x72363ea,0x527c829,0x3418be4,0x1ca7357,0xda4f4e,0x594efd,0x1f1058,0x90f6f,0x22caa,0x6b0d,0xfdc,0x1b3,0x1e,0x1]
theorem c30_checked : chooseTableCheck 30 c30=true := by decide +kernel
theorem check_30_16 : cachedColumnCheck (row 10) 30 16 c30 c16 Cache046.coefficients Cache046.words=true := by decide +kernel
theorem rect_30_16 : (row 10).Rect 30 16 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 30 16 (by decide)
    c30 c16 Cache046.coefficients Cache046.words c30_checked c16_checked
    Cache046.coefficients_checked Cache046.words_checked check_30_16
end Strichartz.Med.Finite31.Row10ExtraN046
