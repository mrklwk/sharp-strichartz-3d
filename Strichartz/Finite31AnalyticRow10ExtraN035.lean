module

public import Strichartz.Finite31AnalyticCache035
import all Strichartz.Finite31AnalyticCache035

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN035
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c11 : List ℕ := [0x1,0xb,0x37,0xa5,0x14a,0x1ce,0x1ce,0x14a,0xa5,0x37,0xb,0x1]
theorem c11_checked : chooseTableCheck 11 c11=true := by decide +kernel
def c24 : List ℕ := [0x1,0x18,0x114,0x7e8,0x2982,0xa608,0x20dc4,0x547f8,0xb38ef,0x13f370,0x1ded28,0x261690,0x29431c,0x261690,0x1ded28,0x13f370,0xb38ef,0x547f8,0x20dc4,0xa608,0x2982,0x7e8,0x114,0x18,0x1]
theorem c24_checked : chooseTableCheck 24 c24=true := by decide +kernel
theorem check_24_11 : cachedColumnCheck (row 10) 24 11 c24 c11 Cache035.coefficients Cache035.words=true := by decide +kernel
theorem rect_24_11 : (row 10).Rect 24 11 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 24 11 (by decide)
    c24 c11 Cache035.coefficients Cache035.words c24_checked c11_checked
    Cache035.coefficients_checked Cache035.words_checked check_24_11
end Strichartz.Med.Finite31.Row10ExtraN035
