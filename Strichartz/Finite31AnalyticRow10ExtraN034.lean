module

public import Strichartz.Finite31AnalyticCache034
import all Strichartz.Finite31AnalyticCache034

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN034
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c10 : List ℕ := [0x1,0xa,0x2d,0x78,0xd2,0xfc,0xd2,0x78,0x2d,0xa,0x1]
theorem c10_checked : chooseTableCheck 10 c10=true := by decide +kernel
def c11 : List ℕ := [0x1,0xb,0x37,0xa5,0x14a,0x1ce,0x1ce,0x14a,0xa5,0x37,0xb,0x1]
theorem c11_checked : chooseTableCheck 11 c11=true := by decide +kernel
def c23 : List ℕ := [0x1,0x17,0xfd,0x6eb,0x2297,0x8371,0x18a53,0x3bda5,0x77b4a,0xc7826,0x117502,0x14a18e,0x14a18e,0x117502,0xc7826,0x77b4a,0x3bda5,0x18a53,0x8371,0x2297,0x6eb,0xfd,0x17,0x1]
theorem c23_checked : chooseTableCheck 23 c23=true := by decide +kernel
def c24 : List ℕ := [0x1,0x18,0x114,0x7e8,0x2982,0xa608,0x20dc4,0x547f8,0xb38ef,0x13f370,0x1ded28,0x261690,0x29431c,0x261690,0x1ded28,0x13f370,0xb38ef,0x547f8,0x20dc4,0xa608,0x2982,0x7e8,0x114,0x18,0x1]
theorem c24_checked : chooseTableCheck 24 c24=true := by decide +kernel
theorem check_24_10 : cachedColumnCheck (row 10) 24 10 c24 c10 Cache034.coefficients Cache034.words=true := by decide +kernel
theorem rect_24_10 : (row 10).Rect 24 10 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 24 10 (by decide)
    c24 c10 Cache034.coefficients Cache034.words c24_checked c10_checked
    Cache034.coefficients_checked Cache034.words_checked check_24_10
theorem check_23_11 : cachedColumnCheck (row 10) 23 11 c23 c11 Cache034.coefficients Cache034.words=true := by decide +kernel
theorem rect_23_11 : (row 10).Rect 23 11 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 23 11 (by decide)
    c23 c11 Cache034.coefficients Cache034.words c23_checked c11_checked
    Cache034.coefficients_checked Cache034.words_checked check_23_11
end Strichartz.Med.Finite31.Row10ExtraN034
