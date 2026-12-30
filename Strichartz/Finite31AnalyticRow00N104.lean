module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache104
import all Strichartz.Finite31AnalyticCache104
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N104
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_62_42 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 62 42 Cache104.coefficients Cache104.words=true := by decide +kernel
theorem rect_62_42 : (row 0).Rect 62 42 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 62 42
    (by decide) (by decide) (by decide) Cache104.coefficients Cache104.words
    Cache104.coefficients_checked Cache104.words_checked check_62_42
theorem check_61_43 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 61 43 Cache104.coefficients Cache104.words=true := by decide +kernel
theorem rect_61_43 : (row 0).Rect 61 43 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 61 43
    (by decide) (by decide) (by decide) Cache104.coefficients Cache104.words
    Cache104.coefficients_checked Cache104.words_checked check_61_43
end Strichartz.Med.Finite31.Row00N104
