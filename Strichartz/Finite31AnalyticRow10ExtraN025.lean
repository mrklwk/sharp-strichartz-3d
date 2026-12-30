module

public import Strichartz.Finite31AnalyticCache025
import all Strichartz.Finite31AnalyticCache025

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN025
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c6 : List ℕ := [0x1,0x6,0xf,0x14,0xf,0x6,0x1]
theorem c6_checked : chooseTableCheck 6 c6=true := by decide +kernel
def c7 : List ℕ := [0x1,0x7,0x15,0x23,0x23,0x15,0x7,0x1]
theorem c7_checked : chooseTableCheck 7 c7=true := by decide +kernel
def c18 : List ℕ := [0x1,0x12,0x99,0x330,0xbf4,0x2178,0x4884,0x7c50,0xaaee,0xbdec,0xaaee,0x7c50,0x4884,0x2178,0xbf4,0x330,0x99,0x12,0x1]
theorem c18_checked : chooseTableCheck 18 c18=true := by decide +kernel
def c19 : List ℕ := [0x1,0x13,0xab,0x3c9,0xf24,0x2d6c,0x69fc,0xc4d4,0x1273e,0x168da,0x168da,0x1273e,0xc4d4,0x69fc,0x2d6c,0xf24,0x3c9,0xab,0x13,0x1]
theorem c19_checked : chooseTableCheck 19 c19=true := by decide +kernel
theorem check_19_6 : cachedColumnCheck (row 10) 19 6 c19 c6 Cache025.coefficients Cache025.words=true := by decide +kernel
theorem rect_19_6 : (row 10).Rect 19 6 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 19 6 (by decide)
    c19 c6 Cache025.coefficients Cache025.words c19_checked c6_checked
    Cache025.coefficients_checked Cache025.words_checked check_19_6
theorem check_18_7 : cachedColumnCheck (row 10) 18 7 c18 c7 Cache025.coefficients Cache025.words=true := by decide +kernel
theorem rect_18_7 : (row 10).Rect 18 7 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 18 7 (by decide)
    c18 c7 Cache025.coefficients Cache025.words c18_checked c7_checked
    Cache025.coefficients_checked Cache025.words_checked check_18_7
end Strichartz.Med.Finite31.Row10ExtraN025
