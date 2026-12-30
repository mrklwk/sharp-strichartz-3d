module

public import Strichartz.Finite31AnalyticCache037
import all Strichartz.Finite31AnalyticCache037

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN037
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c12 : List ℕ := [0x1,0xc,0x42,0xdc,0x1ef,0x318,0x39c,0x318,0x1ef,0xdc,0x42,0xc,0x1]
theorem c12_checked : chooseTableCheck 12 c12=true := by decide +kernel
def c25 : List ℕ := [0x1,0x19,0x12c,0x8fc,0x316a,0xcf8a,0x2b3cc,0x755bc,0x1080e7,0x1f2c5f,0x31e098,0x4403b8,0x4f59ac,0x4f59ac,0x4403b8,0x31e098,0x1f2c5f,0x1080e7,0x755bc,0x2b3cc,0xcf8a,0x316a,0x8fc,0x12c,0x19,0x1]
theorem c25_checked : chooseTableCheck 25 c25=true := by decide +kernel
theorem check_25_12 : cachedColumnCheck (row 10) 25 12 c25 c12 Cache037.coefficients Cache037.words=true := by decide +kernel
theorem rect_25_12 : (row 10).Rect 25 12 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 25 12 (by decide)
    c25 c12 Cache037.coefficients Cache037.words c25_checked c12_checked
    Cache037.coefficients_checked Cache037.words_checked check_25_12
end Strichartz.Med.Finite31.Row10ExtraN037
