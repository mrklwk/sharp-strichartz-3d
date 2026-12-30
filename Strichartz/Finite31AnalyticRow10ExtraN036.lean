module

public import Strichartz.Finite31AnalyticCache036
import all Strichartz.Finite31AnalyticCache036

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN036
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c11 : List ℕ := [0x1,0xb,0x37,0xa5,0x14a,0x1ce,0x1ce,0x14a,0xa5,0x37,0xb,0x1]
theorem c11_checked : chooseTableCheck 11 c11=true := by decide +kernel
def c12 : List ℕ := [0x1,0xc,0x42,0xdc,0x1ef,0x318,0x39c,0x318,0x1ef,0xdc,0x42,0xc,0x1]
theorem c12_checked : chooseTableCheck 12 c12=true := by decide +kernel
def c24 : List ℕ := [0x1,0x18,0x114,0x7e8,0x2982,0xa608,0x20dc4,0x547f8,0xb38ef,0x13f370,0x1ded28,0x261690,0x29431c,0x261690,0x1ded28,0x13f370,0xb38ef,0x547f8,0x20dc4,0xa608,0x2982,0x7e8,0x114,0x18,0x1]
theorem c24_checked : chooseTableCheck 24 c24=true := by decide +kernel
def c25 : List ℕ := [0x1,0x19,0x12c,0x8fc,0x316a,0xcf8a,0x2b3cc,0x755bc,0x1080e7,0x1f2c5f,0x31e098,0x4403b8,0x4f59ac,0x4f59ac,0x4403b8,0x31e098,0x1f2c5f,0x1080e7,0x755bc,0x2b3cc,0xcf8a,0x316a,0x8fc,0x12c,0x19,0x1]
theorem c25_checked : chooseTableCheck 25 c25=true := by decide +kernel
theorem check_25_11 : cachedColumnCheck (row 10) 25 11 c25 c11 Cache036.coefficients Cache036.words=true := by decide +kernel
theorem rect_25_11 : (row 10).Rect 25 11 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 25 11 (by decide)
    c25 c11 Cache036.coefficients Cache036.words c25_checked c11_checked
    Cache036.coefficients_checked Cache036.words_checked check_25_11
theorem check_24_12 : cachedColumnCheck (row 10) 24 12 c24 c12 Cache036.coefficients Cache036.words=true := by decide +kernel
theorem rect_24_12 : (row 10).Rect 24 12 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 24 12 (by decide)
    c24 c12 Cache036.coefficients Cache036.words c24_checked c12_checked
    Cache036.coefficients_checked Cache036.words_checked check_24_12
end Strichartz.Med.Finite31.Row10ExtraN036
