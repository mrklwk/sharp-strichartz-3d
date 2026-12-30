module

public import Strichartz.Finite31AnalyticCache045
import all Strichartz.Finite31AnalyticCache045

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN045
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c16 : List ℕ := [0x1,0x10,0x78,0x230,0x71c,0x1110,0x1f48,0x2cb0,0x3246,0x2cb0,0x1f48,0x1110,0x71c,0x230,0x78,0x10,0x1]
theorem c16_checked : chooseTableCheck 16 c16=true := by decide +kernel
def c29 : List ℕ := [0x1,0x1d,0x196,0xe46,0x5cc7,0x1cfe3,0x73f8c,0x17d0cc,0x417e31,0x98d11d,0x131a23a,0x20fe9aa,0x317de7f,0x40b856b,0x49f73e8,0x49f73e8,0x40b856b,0x317de7f,0x20fe9aa,0x131a23a,0x98d11d,0x417e31,0x17d0cc,0x73f8c,0x1cfe3,0x5cc7,0xe46,0x196,0x1d,0x1]
theorem c29_checked : chooseTableCheck 29 c29=true := by decide +kernel
theorem check_29_16 : cachedColumnCheck (row 10) 29 16 c29 c16 Cache045.coefficients Cache045.words=true := by decide +kernel
theorem rect_29_16 : (row 10).Rect 29 16 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 29 16 (by decide)
    c29 c16 Cache045.coefficients Cache045.words c29_checked c16_checked
    Cache045.coefficients_checked Cache045.words_checked check_29_16
end Strichartz.Med.Finite31.Row10ExtraN045
