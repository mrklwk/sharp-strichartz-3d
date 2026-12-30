module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache039
import all Strichartz.Finite31AnalyticCache039
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N039
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_27_12 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 12 Cache039.coefficients Cache039.words=true := by decide +kernel
theorem rect_27_12 : (row 10).Rect 27 12 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 12
    (by decide) (by decide) (by decide) Cache039.coefficients Cache039.words
    Cache039.coefficients_checked Cache039.words_checked check_27_12
end Strichartz.Med.Finite31.Row10N039
