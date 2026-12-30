module

public import Strichartz.Finite31AnalyticCache044
import all Strichartz.Finite31AnalyticCache044

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN044
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c15 : List ℕ := [0x1,0xf,0x69,0x1c7,0x555,0xbbb,0x138d,0x1923,0x1923,0x138d,0xbbb,0x555,0x1c7,0x69,0xf,0x1]
theorem c15_checked : chooseTableCheck 15 c15=true := by decide +kernel
def c29 : List ℕ := [0x1,0x1d,0x196,0xe46,0x5cc7,0x1cfe3,0x73f8c,0x17d0cc,0x417e31,0x98d11d,0x131a23a,0x20fe9aa,0x317de7f,0x40b856b,0x49f73e8,0x49f73e8,0x40b856b,0x317de7f,0x20fe9aa,0x131a23a,0x98d11d,0x417e31,0x17d0cc,0x73f8c,0x1cfe3,0x5cc7,0xe46,0x196,0x1d,0x1]
theorem c29_checked : chooseTableCheck 29 c29=true := by decide +kernel
theorem check_29_15 : cachedColumnCheck (row 10) 29 15 c29 c15 Cache044.coefficients Cache044.words=true := by decide +kernel
theorem rect_29_15 : (row 10).Rect 29 15 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 29 15 (by decide)
    c29 c15 Cache044.coefficients Cache044.words c29_checked c15_checked
    Cache044.coefficients_checked Cache044.words_checked check_29_15
end Strichartz.Med.Finite31.Row10ExtraN044
