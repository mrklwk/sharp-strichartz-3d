module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache108
import all Strichartz.Finite31AnalyticCache108
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N108
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_64_44 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 64 44 Cache108.coefficients Cache108.words=true := by decide +kernel
theorem rect_64_44 : (row 0).Rect 64 44 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 64 44
    (by decide) (by decide) (by decide) Cache108.coefficients Cache108.words
    Cache108.coefficients_checked Cache108.words_checked check_64_44
theorem check_63_45 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 63 45 Cache108.coefficients Cache108.words=true := by decide +kernel
theorem rect_63_45 : (row 0).Rect 63 45 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 63 45
    (by decide) (by decide) (by decide) Cache108.coefficients Cache108.words
    Cache108.coefficients_checked Cache108.words_checked check_63_45
end Strichartz.Med.Finite31.Row00N108
