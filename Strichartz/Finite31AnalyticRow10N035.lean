module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache035
import all Strichartz.Finite31AnalyticCache035
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N035
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_25_10 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 25 10 Cache035.coefficients Cache035.words=true := by decide +kernel
theorem rect_25_10 : (row 10).Rect 25 10 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 25 10
    (by decide) (by decide) (by decide) Cache035.coefficients Cache035.words
    Cache035.coefficients_checked Cache035.words_checked check_25_10
end Strichartz.Med.Finite31.Row10N035
