module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache124
import all Strichartz.Finite31AnalyticCache124
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N124
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_73_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 51 Cache124.coefficients Cache124.words=true := by decide +kernel
theorem rect_73_51 : (row 0).Rect 73 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 51
    (by decide) (by decide) (by decide) Cache124.coefficients Cache124.words
    Cache124.coefficients_checked Cache124.words_checked check_73_51
theorem check_72_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 52 Cache124.coefficients Cache124.words=true := by decide +kernel
theorem rect_72_52 : (row 0).Rect 72 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 52
    (by decide) (by decide) (by decide) Cache124.coefficients Cache124.words
    Cache124.coefficients_checked Cache124.words_checked check_72_52
theorem check_71_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 53 Cache124.coefficients Cache124.words=true := by decide +kernel
theorem rect_71_53 : (row 0).Rect 71 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 53
    (by decide) (by decide) (by decide) Cache124.coefficients Cache124.words
    Cache124.coefficients_checked Cache124.words_checked check_71_53
theorem check_70_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 54 Cache124.coefficients Cache124.words=true := by decide +kernel
theorem rect_70_54 : (row 0).Rect 70 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 54
    (by decide) (by decide) (by decide) Cache124.coefficients Cache124.words
    Cache124.coefficients_checked Cache124.words_checked check_70_54
end Strichartz.Med.Finite31.Row00N124
