module

public import Strichartz.Finite31AnalyticCache027
import all Strichartz.Finite31AnalyticCache027

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN027
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c7 : List ℕ := [0x1,0x7,0x15,0x23,0x23,0x15,0x7,0x1]
theorem c7_checked : chooseTableCheck 7 c7=true := by decide +kernel
def c8 : List ℕ := [0x1,0x8,0x1c,0x38,0x46,0x38,0x1c,0x8,0x1]
theorem c8_checked : chooseTableCheck 8 c8=true := by decide +kernel
def c19 : List ℕ := [0x1,0x13,0xab,0x3c9,0xf24,0x2d6c,0x69fc,0xc4d4,0x1273e,0x168da,0x168da,0x1273e,0xc4d4,0x69fc,0x2d6c,0xf24,0x3c9,0xab,0x13,0x1]
theorem c19_checked : chooseTableCheck 19 c19=true := by decide +kernel
def c20 : List ℕ := [0x1,0x14,0xbe,0x474,0x12ed,0x3c90,0x9768,0x12ed0,0x1ec12,0x29018,0x2d1b4,0x29018,0x1ec12,0x12ed0,0x9768,0x3c90,0x12ed,0x474,0xbe,0x14,0x1]
theorem c20_checked : chooseTableCheck 20 c20=true := by decide +kernel
theorem check_20_7 : cachedColumnCheck (row 10) 20 7 c20 c7 Cache027.coefficients Cache027.words=true := by decide +kernel
theorem rect_20_7 : (row 10).Rect 20 7 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 20 7 (by decide)
    c20 c7 Cache027.coefficients Cache027.words c20_checked c7_checked
    Cache027.coefficients_checked Cache027.words_checked check_20_7
theorem check_19_8 : cachedColumnCheck (row 10) 19 8 c19 c8 Cache027.coefficients Cache027.words=true := by decide +kernel
theorem rect_19_8 : (row 10).Rect 19 8 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 19 8 (by decide)
    c19 c8 Cache027.coefficients Cache027.words c19_checked c8_checked
    Cache027.coefficients_checked Cache027.words_checked check_19_8
end Strichartz.Med.Finite31.Row10ExtraN027
