module

public import Strichartz.Finite31AnalyticCache024
import all Strichartz.Finite31AnalyticCache024

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN024
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c6 : List ℕ := [0x1,0x6,0xf,0x14,0xf,0x6,0x1]
theorem c6_checked : chooseTableCheck 6 c6=true := by decide +kernel
def c7 : List ℕ := [0x1,0x7,0x15,0x23,0x23,0x15,0x7,0x1]
theorem c7_checked : chooseTableCheck 7 c7=true := by decide +kernel
def c17 : List ℕ := [0x1,0x11,0x88,0x2a8,0x94c,0x182c,0x3058,0x4bf8,0x5ef6,0x5ef6,0x4bf8,0x3058,0x182c,0x94c,0x2a8,0x88,0x11,0x1]
theorem c17_checked : chooseTableCheck 17 c17=true := by decide +kernel
def c18 : List ℕ := [0x1,0x12,0x99,0x330,0xbf4,0x2178,0x4884,0x7c50,0xaaee,0xbdec,0xaaee,0x7c50,0x4884,0x2178,0xbf4,0x330,0x99,0x12,0x1]
theorem c18_checked : chooseTableCheck 18 c18=true := by decide +kernel
theorem check_18_6 : cachedColumnCheck (row 10) 18 6 c18 c6 Cache024.coefficients Cache024.words=true := by decide +kernel
theorem rect_18_6 : (row 10).Rect 18 6 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 18 6 (by decide)
    c18 c6 Cache024.coefficients Cache024.words c18_checked c6_checked
    Cache024.coefficients_checked Cache024.words_checked check_18_6
theorem check_17_7 : cachedColumnCheck (row 10) 17 7 c17 c7 Cache024.coefficients Cache024.words=true := by decide +kernel
theorem rect_17_7 : (row 10).Rect 17 7 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 17 7 (by decide)
    c17 c7 Cache024.coefficients Cache024.words c17_checked c7_checked
    Cache024.coefficients_checked Cache024.words_checked check_17_7
end Strichartz.Med.Finite31.Row10ExtraN024
