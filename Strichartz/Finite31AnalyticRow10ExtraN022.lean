module

public import Strichartz.Finite31AnalyticCache022
import all Strichartz.Finite31AnalyticCache022

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN022
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c5 : List ℕ := [0x1,0x5,0xa,0xa,0x5,0x1]
theorem c5_checked : chooseTableCheck 5 c5=true := by decide +kernel
def c6 : List ℕ := [0x1,0x6,0xf,0x14,0xf,0x6,0x1]
theorem c6_checked : chooseTableCheck 6 c6=true := by decide +kernel
def c16 : List ℕ := [0x1,0x10,0x78,0x230,0x71c,0x1110,0x1f48,0x2cb0,0x3246,0x2cb0,0x1f48,0x1110,0x71c,0x230,0x78,0x10,0x1]
theorem c16_checked : chooseTableCheck 16 c16=true := by decide +kernel
def c17 : List ℕ := [0x1,0x11,0x88,0x2a8,0x94c,0x182c,0x3058,0x4bf8,0x5ef6,0x5ef6,0x4bf8,0x3058,0x182c,0x94c,0x2a8,0x88,0x11,0x1]
theorem c17_checked : chooseTableCheck 17 c17=true := by decide +kernel
theorem check_17_5 : cachedColumnCheck (row 10) 17 5 c17 c5 Cache022.coefficients Cache022.words=true := by decide +kernel
theorem rect_17_5 : (row 10).Rect 17 5 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 17 5 (by decide)
    c17 c5 Cache022.coefficients Cache022.words c17_checked c5_checked
    Cache022.coefficients_checked Cache022.words_checked check_17_5
theorem check_16_6 : cachedColumnCheck (row 10) 16 6 c16 c6 Cache022.coefficients Cache022.words=true := by decide +kernel
theorem rect_16_6 : (row 10).Rect 16 6 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 16 6 (by decide)
    c16 c6 Cache022.coefficients Cache022.words c16_checked c6_checked
    Cache022.coefficients_checked Cache022.words_checked check_16_6
end Strichartz.Med.Finite31.Row10ExtraN022
