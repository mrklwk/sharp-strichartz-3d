module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache033
import all Strichartz.Finite31AnalyticCache033
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N033
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_24_9 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 24 9 Cache033.coefficients Cache033.words=true := by decide +kernel
theorem rect_24_9 : (row 10).Rect 24 9 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 24 9
    (by decide) (by decide) (by decide) Cache033.coefficients Cache033.words
    Cache033.coefficients_checked Cache033.words_checked check_24_9
end Strichartz.Med.Finite31.Row10N033
