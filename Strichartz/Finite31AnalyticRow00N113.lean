module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache113
import all Strichartz.Finite31AnalyticCache113
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N113
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_67_46 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 46 Cache113.coefficients Cache113.words=true := by decide +kernel
theorem rect_67_46 : (row 0).Rect 67 46 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 46
    (by decide) (by decide) (by decide) Cache113.coefficients Cache113.words
    Cache113.coefficients_checked Cache113.words_checked check_67_46
theorem check_66_47 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 47 Cache113.coefficients Cache113.words=true := by decide +kernel
theorem rect_66_47 : (row 0).Rect 66 47 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 47
    (by decide) (by decide) (by decide) Cache113.coefficients Cache113.words
    Cache113.coefficients_checked Cache113.words_checked check_66_47
theorem check_65_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 48 Cache113.coefficients Cache113.words=true := by decide +kernel
theorem rect_65_48 : (row 0).Rect 65 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 48
    (by decide) (by decide) (by decide) Cache113.coefficients Cache113.words
    Cache113.coefficients_checked Cache113.words_checked check_65_48
end Strichartz.Med.Finite31.Row00N113
