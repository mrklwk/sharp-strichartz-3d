module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache112
import all Strichartz.Finite31AnalyticCache112
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N112
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_66_46 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 46 Cache112.coefficients Cache112.words=true := by decide +kernel
theorem rect_66_46 : (row 0).Rect 66 46 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 46
    (by decide) (by decide) (by decide) Cache112.coefficients Cache112.words
    Cache112.coefficients_checked Cache112.words_checked check_66_46
theorem check_65_47 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 47 Cache112.coefficients Cache112.words=true := by decide +kernel
theorem rect_65_47 : (row 0).Rect 65 47 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 47
    (by decide) (by decide) (by decide) Cache112.coefficients Cache112.words
    Cache112.coefficients_checked Cache112.words_checked check_65_47
theorem check_64_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 64 48 Cache112.coefficients Cache112.words=true := by decide +kernel
theorem rect_64_48 : (row 0).Rect 64 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 64 48
    (by decide) (by decide) (by decide) Cache112.coefficients Cache112.words
    Cache112.coefficients_checked Cache112.words_checked check_64_48
end Strichartz.Med.Finite31.Row00N112
