module

public import Strichartz.Finite31AnalyticCache019
import all Strichartz.Finite31AnalyticCache019

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN019
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c4 : List ℕ := [0x1,0x4,0x6,0x4,0x1]
theorem c4_checked : chooseTableCheck 4 c4=true := by decide +kernel
def c5 : List ℕ := [0x1,0x5,0xa,0xa,0x5,0x1]
theorem c5_checked : chooseTableCheck 5 c5=true := by decide +kernel
def c14 : List ℕ := [0x1,0xe,0x5b,0x16c,0x3e9,0x7d2,0xbbb,0xd68,0xbbb,0x7d2,0x3e9,0x16c,0x5b,0xe,0x1]
theorem c14_checked : chooseTableCheck 14 c14=true := by decide +kernel
def c15 : List ℕ := [0x1,0xf,0x69,0x1c7,0x555,0xbbb,0x138d,0x1923,0x1923,0x138d,0xbbb,0x555,0x1c7,0x69,0xf,0x1]
theorem c15_checked : chooseTableCheck 15 c15=true := by decide +kernel
theorem check_15_4 : cachedColumnCheck (row 10) 15 4 c15 c4 Cache019.coefficients Cache019.words=true := by decide +kernel
theorem rect_15_4 : (row 10).Rect 15 4 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 15 4 (by decide)
    c15 c4 Cache019.coefficients Cache019.words c15_checked c4_checked
    Cache019.coefficients_checked Cache019.words_checked check_15_4
theorem check_14_5 : cachedColumnCheck (row 10) 14 5 c14 c5 Cache019.coefficients Cache019.words=true := by decide +kernel
theorem rect_14_5 : (row 10).Rect 14 5 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 14 5 (by decide)
    c14 c5 Cache019.coefficients Cache019.words c14_checked c5_checked
    Cache019.coefficients_checked Cache019.words_checked check_14_5
end Strichartz.Med.Finite31.Row10ExtraN019
