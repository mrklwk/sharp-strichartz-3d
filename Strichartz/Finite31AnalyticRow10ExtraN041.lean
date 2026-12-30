module

public import Strichartz.Finite31AnalyticCache041
import all Strichartz.Finite31AnalyticCache041

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN041
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c14 : List ℕ := [0x1,0xe,0x5b,0x16c,0x3e9,0x7d2,0xbbb,0xd68,0xbbb,0x7d2,0x3e9,0x16c,0x5b,0xe,0x1]
theorem c14_checked : chooseTableCheck 14 c14=true := by decide +kernel
def c27 : List ℕ := [0x1,0x1b,0x15f,0xb6d,0x448e,0x13b5a,0x4844a,0xd8cde,0x21e02b,0x4783e9,0x80ba3d,0xc6f147,0x10941b4,0x13210bc,0x13210bc,0x10941b4,0xc6f147,0x80ba3d,0x4783e9,0x21e02b,0xd8cde,0x4844a,0x13b5a,0x448e,0xb6d,0x15f,0x1b,0x1]
theorem c27_checked : chooseTableCheck 27 c27=true := by decide +kernel
theorem check_27_14 : cachedColumnCheck (row 10) 27 14 c27 c14 Cache041.coefficients Cache041.words=true := by decide +kernel
theorem rect_27_14 : (row 10).Rect 27 14 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 27 14 (by decide)
    c27 c14 Cache041.coefficients Cache041.words c27_checked c14_checked
    Cache041.coefficients_checked Cache041.words_checked check_27_14
end Strichartz.Med.Finite31.Row10ExtraN041
