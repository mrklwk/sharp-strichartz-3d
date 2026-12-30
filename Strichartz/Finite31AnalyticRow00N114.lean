module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache114
import all Strichartz.Finite31AnalyticCache114
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N114
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_67_47 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 47 Cache114.coefficients Cache114.words=true := by decide +kernel
theorem rect_67_47 : (row 0).Rect 67 47 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 47
    (by decide) (by decide) (by decide) Cache114.coefficients Cache114.words
    Cache114.coefficients_checked Cache114.words_checked check_67_47
theorem check_66_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 48 Cache114.coefficients Cache114.words=true := by decide +kernel
theorem rect_66_48 : (row 0).Rect 66 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 48
    (by decide) (by decide) (by decide) Cache114.coefficients Cache114.words
    Cache114.coefficients_checked Cache114.words_checked check_66_48
theorem check_65_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 49 Cache114.coefficients Cache114.words=true := by decide +kernel
theorem rect_65_49 : (row 0).Rect 65 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 49
    (by decide) (by decide) (by decide) Cache114.coefficients Cache114.words
    Cache114.coefficients_checked Cache114.words_checked check_65_49
end Strichartz.Med.Finite31.Row00N114
