module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache110
import all Strichartz.Finite31AnalyticCache110
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N110
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_65_45 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 45 Cache110.coefficients Cache110.words=true := by decide +kernel
theorem rect_65_45 : (row 0).Rect 65 45 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 45
    (by decide) (by decide) (by decide) Cache110.coefficients Cache110.words
    Cache110.coefficients_checked Cache110.words_checked check_65_45
theorem check_64_46 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 64 46 Cache110.coefficients Cache110.words=true := by decide +kernel
theorem rect_64_46 : (row 0).Rect 64 46 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 64 46
    (by decide) (by decide) (by decide) Cache110.coefficients Cache110.words
    Cache110.coefficients_checked Cache110.words_checked check_64_46
end Strichartz.Med.Finite31.Row00N110
