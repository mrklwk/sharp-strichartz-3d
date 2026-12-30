module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache107
import all Strichartz.Finite31AnalyticCache107
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N107
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_63_44 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 63 44 Cache107.coefficients Cache107.words=true := by decide +kernel
theorem rect_63_44 : (row 0).Rect 63 44 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 63 44
    (by decide) (by decide) (by decide) Cache107.coefficients Cache107.words
    Cache107.coefficients_checked Cache107.words_checked check_63_44
theorem check_62_45 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 62 45 Cache107.coefficients Cache107.words=true := by decide +kernel
theorem rect_62_45 : (row 0).Rect 62 45 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 62 45
    (by decide) (by decide) (by decide) Cache107.coefficients Cache107.words
    Cache107.coefficients_checked Cache107.words_checked check_62_45
end Strichartz.Med.Finite31.Row00N107
