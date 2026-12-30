module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache043
import all Strichartz.Finite31AnalyticCache043
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N043
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_30_13 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 13 Cache043.coefficients Cache043.words=true := by decide +kernel
theorem rect_30_13 : (row 10).Rect 30 13 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 13
    (by decide) (by decide) (by decide) Cache043.coefficients Cache043.words
    Cache043.coefficients_checked Cache043.words_checked check_30_13
theorem check_29_14 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 14 Cache043.coefficients Cache043.words=true := by decide +kernel
theorem rect_29_14 : (row 10).Rect 29 14 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 14
    (by decide) (by decide) (by decide) Cache043.coefficients Cache043.words
    Cache043.coefficients_checked Cache043.words_checked check_29_14
end Strichartz.Med.Finite31.Row10N043
