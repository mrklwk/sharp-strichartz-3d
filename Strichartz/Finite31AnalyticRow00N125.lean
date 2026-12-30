module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache125
import all Strichartz.Finite31AnalyticCache125
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N125
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_73_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 52 Cache125.coefficients Cache125.words=true := by decide +kernel
theorem rect_73_52 : (row 0).Rect 73 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 52
    (by decide) (by decide) (by decide) Cache125.coefficients Cache125.words
    Cache125.coefficients_checked Cache125.words_checked check_73_52
theorem check_72_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 53 Cache125.coefficients Cache125.words=true := by decide +kernel
theorem rect_72_53 : (row 0).Rect 72 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 53
    (by decide) (by decide) (by decide) Cache125.coefficients Cache125.words
    Cache125.coefficients_checked Cache125.words_checked check_72_53
theorem check_71_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 54 Cache125.coefficients Cache125.words=true := by decide +kernel
theorem rect_71_54 : (row 0).Rect 71 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 54
    (by decide) (by decide) (by decide) Cache125.coefficients Cache125.words
    Cache125.coefficients_checked Cache125.words_checked check_71_54
theorem check_70_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 55 Cache125.coefficients Cache125.words=true := by decide +kernel
theorem rect_70_55 : (row 0).Rect 70 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 55
    (by decide) (by decide) (by decide) Cache125.coefficients Cache125.words
    Cache125.coefficients_checked Cache125.words_checked check_70_55
end Strichartz.Med.Finite31.Row00N125
