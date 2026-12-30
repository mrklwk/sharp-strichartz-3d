module

public import Strichartz.Finite31AnalyticCache038
import all Strichartz.Finite31AnalyticCache038

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN038
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c12 : List ℕ := [0x1,0xc,0x42,0xdc,0x1ef,0x318,0x39c,0x318,0x1ef,0xdc,0x42,0xc,0x1]
theorem c12_checked : chooseTableCheck 12 c12=true := by decide +kernel
def c13 : List ℕ := [0x1,0xd,0x4e,0x11e,0x2cb,0x507,0x6b4,0x6b4,0x507,0x2cb,0x11e,0x4e,0xd,0x1]
theorem c13_checked : chooseTableCheck 13 c13=true := by decide +kernel
def c25 : List ℕ := [0x1,0x19,0x12c,0x8fc,0x316a,0xcf8a,0x2b3cc,0x755bc,0x1080e7,0x1f2c5f,0x31e098,0x4403b8,0x4f59ac,0x4f59ac,0x4403b8,0x31e098,0x1f2c5f,0x1080e7,0x755bc,0x2b3cc,0xcf8a,0x316a,0x8fc,0x12c,0x19,0x1]
theorem c25_checked : chooseTableCheck 25 c25=true := by decide +kernel
def c26 : List ℕ := [0x1,0x1a,0x145,0xa28,0x3a66,0x100f4,0x38356,0xa0988,0x17d6a3,0x2fad46,0x510cf7,0x75e450,0x935d64,0x9eb358,0x935d64,0x75e450,0x510cf7,0x2fad46,0x17d6a3,0xa0988,0x38356,0x100f4,0x3a66,0xa28,0x145,0x1a,0x1]
theorem c26_checked : chooseTableCheck 26 c26=true := by decide +kernel
theorem check_26_12 : cachedColumnCheck (row 10) 26 12 c26 c12 Cache038.coefficients Cache038.words=true := by decide +kernel
theorem rect_26_12 : (row 10).Rect 26 12 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 26 12 (by decide)
    c26 c12 Cache038.coefficients Cache038.words c26_checked c12_checked
    Cache038.coefficients_checked Cache038.words_checked check_26_12
theorem check_25_13 : cachedColumnCheck (row 10) 25 13 c25 c13 Cache038.coefficients Cache038.words=true := by decide +kernel
theorem rect_25_13 : (row 10).Rect 25 13 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 25 13 (by decide)
    c25 c13 Cache038.coefficients Cache038.words c25_checked c13_checked
    Cache038.coefficients_checked Cache038.words_checked check_25_13
end Strichartz.Med.Finite31.Row10ExtraN038
