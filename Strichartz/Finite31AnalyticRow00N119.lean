module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache119
import all Strichartz.Finite31AnalyticCache119
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N119
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_70_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 49 Cache119.coefficients Cache119.words=true := by decide +kernel
theorem rect_70_49 : (row 0).Rect 70 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 49
    (by decide) (by decide) (by decide) Cache119.coefficients Cache119.words
    Cache119.coefficients_checked Cache119.words_checked check_70_49
theorem check_69_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 50 Cache119.coefficients Cache119.words=true := by decide +kernel
theorem rect_69_50 : (row 0).Rect 69 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 50
    (by decide) (by decide) (by decide) Cache119.coefficients Cache119.words
    Cache119.coefficients_checked Cache119.words_checked check_69_50
theorem check_68_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 51 Cache119.coefficients Cache119.words=true := by decide +kernel
theorem rect_68_51 : (row 0).Rect 68 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 51
    (by decide) (by decide) (by decide) Cache119.coefficients Cache119.words
    Cache119.coefficients_checked Cache119.words_checked check_68_51
theorem check_67_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 52 Cache119.coefficients Cache119.words=true := by decide +kernel
theorem rect_67_52 : (row 0).Rect 67 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 52
    (by decide) (by decide) (by decide) Cache119.coefficients Cache119.words
    Cache119.coefficients_checked Cache119.words_checked check_67_52
end Strichartz.Med.Finite31.Row00N119
