module

public import Strichartz.Finite31AnalyticCache042
import all Strichartz.Finite31AnalyticCache042

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10ExtraN042
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def c14 : List ℕ := [0x1,0xe,0x5b,0x16c,0x3e9,0x7d2,0xbbb,0xd68,0xbbb,0x7d2,0x3e9,0x16c,0x5b,0xe,0x1]
theorem c14_checked : chooseTableCheck 14 c14=true := by decide +kernel
def c15 : List ℕ := [0x1,0xf,0x69,0x1c7,0x555,0xbbb,0x138d,0x1923,0x1923,0x138d,0xbbb,0x555,0x1c7,0x69,0xf,0x1]
theorem c15_checked : chooseTableCheck 15 c15=true := by decide +kernel
def c27 : List ℕ := [0x1,0x1b,0x15f,0xb6d,0x448e,0x13b5a,0x4844a,0xd8cde,0x21e02b,0x4783e9,0x80ba3d,0xc6f147,0x10941b4,0x13210bc,0x13210bc,0x10941b4,0xc6f147,0x80ba3d,0x4783e9,0x21e02b,0xd8cde,0x4844a,0x13b5a,0x448e,0xb6d,0x15f,0x1b,0x1]
theorem c27_checked : chooseTableCheck 27 c27=true := by decide +kernel
def c28 : List ℕ := [0x1,0x1c,0x17a,0xccc,0x4ffb,0x17fe8,0x5bfa4,0x121128,0x2f6d09,0x696414,0xc83e26,0x147ab84,0x1d032fb,0x23b5270,0x2642178,0x23b5270,0x1d032fb,0x147ab84,0xc83e26,0x696414,0x2f6d09,0x121128,0x5bfa4,0x17fe8,0x4ffb,0xccc,0x17a,0x1c,0x1]
theorem c28_checked : chooseTableCheck 28 c28=true := by decide +kernel
theorem check_28_14 : cachedColumnCheck (row 10) 28 14 c28 c14 Cache042.coefficients Cache042.words=true := by decide +kernel
theorem rect_28_14 : (row 10).Rect 28 14 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 28 14 (by decide)
    c28 c14 Cache042.coefficients Cache042.words c28_checked c14_checked
    Cache042.coefficients_checked Cache042.words_checked check_28_14
theorem check_27_15 : cachedColumnCheck (row 10) 27 15 c27 c15 Cache042.coefficients Cache042.words=true := by decide +kernel
theorem rect_27_15 : (row 10).Rect 27 15 :=
  rect_of_cachedColumn (row 10) (checked 10 (by decide)) 27 15 (by decide)
    c27 c15 Cache042.coefficients Cache042.words c27_checked c15_checked
    Cache042.coefficients_checked Cache042.words_checked check_27_15
end Strichartz.Med.Finite31.Row10ExtraN042
