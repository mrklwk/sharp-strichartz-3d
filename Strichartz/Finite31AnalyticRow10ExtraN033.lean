module

public import Strichartz.Finite31AnalyticCache033
import all Strichartz.Finite31AnalyticCache033

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN033
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c10 : List ℕ := [0x1,0xa,0x2d,0x78,0xd2,0xfc,0xd2,0x78,0x2d,0xa,0x1]
theorem c10_checked : chooseTableCheck 10 c10=true := by decide +kernel
def c11 : List ℕ := [0x1,0xb,0x37,0xa5,0x14a,0x1ce,0x1ce,0x14a,0xa5,0x37,0xb,0x1]
theorem c11_checked : chooseTableCheck 11 c11=true := by decide +kernel
def c22 : List ℕ := [0x1,0x16,0xe7,0x604,0x1c93,0x66de,0x12375,0x29a30,0x4e11a,0x7970c,0x9ddf6,0xac398,0x9ddf6,0x7970c,0x4e11a,0x29a30,0x12375,0x66de,0x1c93,0x604,0xe7,0x16,0x1]
theorem c22_checked : chooseTableCheck 22 c22=true := by decide +kernel
def c23 : List ℕ := [0x1,0x17,0xfd,0x6eb,0x2297,0x8371,0x18a53,0x3bda5,0x77b4a,0xc7826,0x117502,0x14a18e,0x14a18e,0x117502,0xc7826,0x77b4a,0x3bda5,0x18a53,0x8371,0x2297,0x6eb,0xfd,0x17,0x1]
theorem c23_checked : chooseTableCheck 23 c23=true := by decide +kernel
theorem check_23_10 : cachedColumnCheck (row 10) 23 10 c23 c10 Cache033.coefficients Cache033.words=true := by decide +kernel
theorem rect_23_10 : (row 10).Rect 23 10 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 23 10 (by decide)
    c23 c10 Cache033.coefficients Cache033.words c23_checked c10_checked
    Cache033.coefficients_checked Cache033.words_checked check_23_10
theorem check_22_11 : cachedColumnCheck (row 10) 22 11 c22 c11 Cache033.coefficients Cache033.words=true := by decide +kernel
theorem rect_22_11 : (row 10).Rect 22 11 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 22 11 (by decide)
    c22 c11 Cache033.coefficients Cache033.words c22_checked c11_checked
    Cache033.coefficients_checked Cache033.words_checked check_22_11
end Strichartz.Med.Finite31.Row10ExtraN033
