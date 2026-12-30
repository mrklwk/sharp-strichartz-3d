module

public import Strichartz.Finite31AnalyticCache031
import all Strichartz.Finite31AnalyticCache031

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN031
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c9 : List ℕ := [0x1,0x9,0x24,0x54,0x7e,0x7e,0x54,0x24,0x9,0x1]
theorem c9_checked : chooseTableCheck 9 c9=true := by decide +kernel
def c10 : List ℕ := [0x1,0xa,0x2d,0x78,0xd2,0xfc,0xd2,0x78,0x2d,0xa,0x1]
theorem c10_checked : chooseTableCheck 10 c10=true := by decide +kernel
def c21 : List ℕ := [0x1,0x15,0xd2,0x532,0x1761,0x4f7d,0xd3f8,0x1c638,0x31ae2,0x47c2a,0x561cc,0x561cc,0x47c2a,0x31ae2,0x1c638,0xd3f8,0x4f7d,0x1761,0x532,0xd2,0x15,0x1]
theorem c21_checked : chooseTableCheck 21 c21=true := by decide +kernel
def c22 : List ℕ := [0x1,0x16,0xe7,0x604,0x1c93,0x66de,0x12375,0x29a30,0x4e11a,0x7970c,0x9ddf6,0xac398,0x9ddf6,0x7970c,0x4e11a,0x29a30,0x12375,0x66de,0x1c93,0x604,0xe7,0x16,0x1]
theorem c22_checked : chooseTableCheck 22 c22=true := by decide +kernel
theorem check_22_9 : cachedColumnCheck (row 10) 22 9 c22 c9 Cache031.coefficients Cache031.words=true := by decide +kernel
theorem rect_22_9 : (row 10).Rect 22 9 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 22 9 (by decide)
    c22 c9 Cache031.coefficients Cache031.words c22_checked c9_checked
    Cache031.coefficients_checked Cache031.words_checked check_22_9
theorem check_21_10 : cachedColumnCheck (row 10) 21 10 c21 c10 Cache031.coefficients Cache031.words=true := by decide +kernel
theorem rect_21_10 : (row 10).Rect 21 10 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 21 10 (by decide)
    c21 c10 Cache031.coefficients Cache031.words c21_checked c10_checked
    Cache031.coefficients_checked Cache031.words_checked check_21_10
end Strichartz.Med.Finite31.Row10ExtraN031
