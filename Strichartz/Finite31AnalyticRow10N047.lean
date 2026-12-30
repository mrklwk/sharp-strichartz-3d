module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache047
import all Strichartz.Finite31AnalyticCache047
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N047
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_32_15 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 15 Cache047.coefficients Cache047.words=true := by decide +kernel
theorem rect_32_15 : (row 10).Rect 32 15 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 15
    (by decide) (by decide) (by decide) Cache047.coefficients Cache047.words
    Cache047.coefficients_checked Cache047.words_checked check_32_15
theorem check_31_16 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 16 Cache047.coefficients Cache047.words=true := by decide +kernel
theorem rect_31_16 : (row 10).Rect 31 16 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 16
    (by decide) (by decide) (by decide) Cache047.coefficients Cache047.words
    Cache047.coefficients_checked Cache047.words_checked check_31_16
end Strichartz.Med.Finite31.Row10N047
