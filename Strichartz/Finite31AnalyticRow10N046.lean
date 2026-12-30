module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache046
import all Strichartz.Finite31AnalyticCache046
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N046
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_31_15 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 15 Cache046.coefficients Cache046.words=true := by decide +kernel
theorem rect_31_15 : (row 10).Rect 31 15 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 15
    (by decide) (by decide) (by decide) Cache046.coefficients Cache046.words
    Cache046.coefficients_checked Cache046.words_checked check_31_15
end Strichartz.Med.Finite31.Row10N046
