module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache041
import all Strichartz.Finite31AnalyticCache041
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N041
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_28_13 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 13 Cache041.coefficients Cache041.words=true := by decide +kernel
theorem rect_28_13 : (row 10).Rect 28 13 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 13
    (by decide) (by decide) (by decide) Cache041.coefficients Cache041.words
    Cache041.coefficients_checked Cache041.words_checked check_28_13
end Strichartz.Med.Finite31.Row10N041
