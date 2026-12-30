module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache111
import all Strichartz.Finite31AnalyticCache111
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N111
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_66_45 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 45 Cache111.coefficients Cache111.words=true := by decide +kernel
theorem rect_66_45 : (row 0).Rect 66 45 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 45
    (by decide) (by decide) (by decide) Cache111.coefficients Cache111.words
    Cache111.coefficients_checked Cache111.words_checked check_66_45
theorem check_65_46 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 46 Cache111.coefficients Cache111.words=true := by decide +kernel
theorem rect_65_46 : (row 0).Rect 65 46 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 46
    (by decide) (by decide) (by decide) Cache111.coefficients Cache111.words
    Cache111.coefficients_checked Cache111.words_checked check_65_46
theorem check_64_47 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 64 47 Cache111.coefficients Cache111.words=true := by decide +kernel
theorem rect_64_47 : (row 0).Rect 64 47 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 64 47
    (by decide) (by decide) (by decide) Cache111.coefficients Cache111.words
    Cache111.coefficients_checked Cache111.words_checked check_64_47
end Strichartz.Med.Finite31.Row00N111
