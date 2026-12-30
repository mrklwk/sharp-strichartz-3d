module

public import Strichartz.Finite31AnalyticCache040
import all Strichartz.Finite31AnalyticCache040

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN040
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c13 : List ℕ := [0x1,0xd,0x4e,0x11e,0x2cb,0x507,0x6b4,0x6b4,0x507,0x2cb,0x11e,0x4e,0xd,0x1]
theorem c13_checked : chooseTableCheck 13 c13=true := by decide +kernel
def c14 : List ℕ := [0x1,0xe,0x5b,0x16c,0x3e9,0x7d2,0xbbb,0xd68,0xbbb,0x7d2,0x3e9,0x16c,0x5b,0xe,0x1]
theorem c14_checked : chooseTableCheck 14 c14=true := by decide +kernel
def c26 : List ℕ := [0x1,0x1a,0x145,0xa28,0x3a66,0x100f4,0x38356,0xa0988,0x17d6a3,0x2fad46,0x510cf7,0x75e450,0x935d64,0x9eb358,0x935d64,0x75e450,0x510cf7,0x2fad46,0x17d6a3,0xa0988,0x38356,0x100f4,0x3a66,0xa28,0x145,0x1a,0x1]
theorem c26_checked : chooseTableCheck 26 c26=true := by decide +kernel
def c27 : List ℕ := [0x1,0x1b,0x15f,0xb6d,0x448e,0x13b5a,0x4844a,0xd8cde,0x21e02b,0x4783e9,0x80ba3d,0xc6f147,0x10941b4,0x13210bc,0x13210bc,0x10941b4,0xc6f147,0x80ba3d,0x4783e9,0x21e02b,0xd8cde,0x4844a,0x13b5a,0x448e,0xb6d,0x15f,0x1b,0x1]
theorem c27_checked : chooseTableCheck 27 c27=true := by decide +kernel
theorem check_27_13 : cachedColumnCheck (row 10) 27 13 c27 c13 Cache040.coefficients Cache040.words=true := by decide +kernel
theorem rect_27_13 : (row 10).Rect 27 13 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 27 13 (by decide)
    c27 c13 Cache040.coefficients Cache040.words c27_checked c13_checked
    Cache040.coefficients_checked Cache040.words_checked check_27_13
theorem check_26_14 : cachedColumnCheck (row 10) 26 14 c26 c14 Cache040.coefficients Cache040.words=true := by decide +kernel
theorem rect_26_14 : (row 10).Rect 26 14 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 26 14 (by decide)
    c26 c14 Cache040.coefficients Cache040.words c26_checked c14_checked
    Cache040.coefficients_checked Cache040.words_checked check_26_14
end Strichartz.Med.Finite31.Row10ExtraN040
