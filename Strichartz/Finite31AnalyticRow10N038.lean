module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache038
import all Strichartz.Finite31AnalyticCache038
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N038
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_27_11 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 11 Cache038.coefficients Cache038.words=true := by decide +kernel
theorem rect_27_11 : (row 10).Rect 27 11 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 11
    (by decide) (by decide) (by decide) Cache038.coefficients Cache038.words
    Cache038.coefficients_checked Cache038.words_checked check_27_11
end Strichartz.Med.Finite31.Row10N038
