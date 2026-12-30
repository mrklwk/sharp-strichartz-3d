module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache131
import all Strichartz.Finite31AnalyticCache131
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N131
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_76_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 55 Cache131.coefficients Cache131.words=true := by decide +kernel
theorem rect_76_55 : (row 0).Rect 76 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 55
    (by decide) (by decide) (by decide) Cache131.coefficients Cache131.words
    Cache131.coefficients_checked Cache131.words_checked check_76_55
theorem check_75_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 56 Cache131.coefficients Cache131.words=true := by decide +kernel
theorem rect_75_56 : (row 0).Rect 75 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 56
    (by decide) (by decide) (by decide) Cache131.coefficients Cache131.words
    Cache131.coefficients_checked Cache131.words_checked check_75_56
theorem check_74_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 57 Cache131.coefficients Cache131.words=true := by decide +kernel
theorem rect_74_57 : (row 0).Rect 74 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 57
    (by decide) (by decide) (by decide) Cache131.coefficients Cache131.words
    Cache131.coefficients_checked Cache131.words_checked check_74_57
theorem check_73_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 58 Cache131.coefficients Cache131.words=true := by decide +kernel
theorem rect_73_58 : (row 0).Rect 73 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 58
    (by decide) (by decide) (by decide) Cache131.coefficients Cache131.words
    Cache131.coefficients_checked Cache131.words_checked check_73_58
end Strichartz.Med.Finite31.Row00N131
