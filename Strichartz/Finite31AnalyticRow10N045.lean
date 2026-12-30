module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache045
import all Strichartz.Finite31AnalyticCache045
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N045
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_31_14 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 14 Cache045.coefficients Cache045.words=true := by decide +kernel
theorem rect_31_14 : (row 10).Rect 31 14 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 14
    (by decide) (by decide) (by decide) Cache045.coefficients Cache045.words
    Cache045.coefficients_checked Cache045.words_checked check_31_14
theorem check_30_15 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 15 Cache045.coefficients Cache045.words=true := by decide +kernel
theorem rect_30_15 : (row 10).Rect 30 15 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 15
    (by decide) (by decide) (by decide) Cache045.coefficients Cache045.words
    Cache045.coefficients_checked Cache045.words_checked check_30_15
end Strichartz.Med.Finite31.Row10N045
