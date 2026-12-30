module

public import Strichartz.Finite31AnalyticCache026
import all Strichartz.Finite31AnalyticCache026

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN026
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c7 : List ℕ := [0x1,0x7,0x15,0x23,0x23,0x15,0x7,0x1]
theorem c7_checked : chooseTableCheck 7 c7=true := by decide +kernel
def c8 : List ℕ := [0x1,0x8,0x1c,0x38,0x46,0x38,0x1c,0x8,0x1]
theorem c8_checked : chooseTableCheck 8 c8=true := by decide +kernel
def c18 : List ℕ := [0x1,0x12,0x99,0x330,0xbf4,0x2178,0x4884,0x7c50,0xaaee,0xbdec,0xaaee,0x7c50,0x4884,0x2178,0xbf4,0x330,0x99,0x12,0x1]
theorem c18_checked : chooseTableCheck 18 c18=true := by decide +kernel
def c19 : List ℕ := [0x1,0x13,0xab,0x3c9,0xf24,0x2d6c,0x69fc,0xc4d4,0x1273e,0x168da,0x168da,0x1273e,0xc4d4,0x69fc,0x2d6c,0xf24,0x3c9,0xab,0x13,0x1]
theorem c19_checked : chooseTableCheck 19 c19=true := by decide +kernel
theorem check_19_7 : cachedColumnCheck (row 10) 19 7 c19 c7 Cache026.coefficients Cache026.words=true := by decide +kernel
theorem rect_19_7 : (row 10).Rect 19 7 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 19 7 (by decide)
    c19 c7 Cache026.coefficients Cache026.words c19_checked c7_checked
    Cache026.coefficients_checked Cache026.words_checked check_19_7
theorem check_18_8 : cachedColumnCheck (row 10) 18 8 c18 c8 Cache026.coefficients Cache026.words=true := by decide +kernel
theorem rect_18_8 : (row 10).Rect 18 8 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 18 8 (by decide)
    c18 c8 Cache026.coefficients Cache026.words c18_checked c8_checked
    Cache026.coefficients_checked Cache026.words_checked check_18_8
end Strichartz.Med.Finite31.Row10ExtraN026
