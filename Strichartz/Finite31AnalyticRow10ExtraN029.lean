module

public import Strichartz.Finite31AnalyticCache029
import all Strichartz.Finite31AnalyticCache029

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN029
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c8 : List ℕ := [0x1,0x8,0x1c,0x38,0x46,0x38,0x1c,0x8,0x1]
theorem c8_checked : chooseTableCheck 8 c8=true := by decide +kernel
def c9 : List ℕ := [0x1,0x9,0x24,0x54,0x7e,0x7e,0x54,0x24,0x9,0x1]
theorem c9_checked : chooseTableCheck 9 c9=true := by decide +kernel
def c20 : List ℕ := [0x1,0x14,0xbe,0x474,0x12ed,0x3c90,0x9768,0x12ed0,0x1ec12,0x29018,0x2d1b4,0x29018,0x1ec12,0x12ed0,0x9768,0x3c90,0x12ed,0x474,0xbe,0x14,0x1]
theorem c20_checked : chooseTableCheck 20 c20=true := by decide +kernel
def c21 : List ℕ := [0x1,0x15,0xd2,0x532,0x1761,0x4f7d,0xd3f8,0x1c638,0x31ae2,0x47c2a,0x561cc,0x561cc,0x47c2a,0x31ae2,0x1c638,0xd3f8,0x4f7d,0x1761,0x532,0xd2,0x15,0x1]
theorem c21_checked : chooseTableCheck 21 c21=true := by decide +kernel
theorem check_21_8 : cachedColumnCheck (row 10) 21 8 c21 c8 Cache029.coefficients Cache029.words=true := by decide +kernel
theorem rect_21_8 : (row 10).Rect 21 8 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 21 8 (by decide)
    c21 c8 Cache029.coefficients Cache029.words c21_checked c8_checked
    Cache029.coefficients_checked Cache029.words_checked check_21_8
theorem check_20_9 : cachedColumnCheck (row 10) 20 9 c20 c9 Cache029.coefficients Cache029.words=true := by decide +kernel
theorem rect_20_9 : (row 10).Rect 20 9 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 20 9 (by decide)
    c20 c9 Cache029.coefficients Cache029.words c20_checked c9_checked
    Cache029.coefficients_checked Cache029.words_checked check_20_9
end Strichartz.Med.Finite31.Row10ExtraN029
