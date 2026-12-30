module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache123
import all Strichartz.Finite31AnalyticCache123
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N123
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_72_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 51 Cache123.coefficients Cache123.words=true := by decide +kernel
theorem rect_72_51 : (row 0).Rect 72 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 51
    (by decide) (by decide) (by decide) Cache123.coefficients Cache123.words
    Cache123.coefficients_checked Cache123.words_checked check_72_51
theorem check_71_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 52 Cache123.coefficients Cache123.words=true := by decide +kernel
theorem rect_71_52 : (row 0).Rect 71 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 52
    (by decide) (by decide) (by decide) Cache123.coefficients Cache123.words
    Cache123.coefficients_checked Cache123.words_checked check_71_52
theorem check_70_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 53 Cache123.coefficients Cache123.words=true := by decide +kernel
theorem rect_70_53 : (row 0).Rect 70 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 53
    (by decide) (by decide) (by decide) Cache123.coefficients Cache123.words
    Cache123.coefficients_checked Cache123.words_checked check_70_53
theorem check_69_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 54 Cache123.coefficients Cache123.words=true := by decide +kernel
theorem rect_69_54 : (row 0).Rect 69 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 54
    (by decide) (by decide) (by decide) Cache123.coefficients Cache123.words
    Cache123.coefficients_checked Cache123.words_checked check_69_54
end Strichartz.Med.Finite31.Row00N123
