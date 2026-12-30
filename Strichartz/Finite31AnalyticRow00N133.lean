module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache133
import all Strichartz.Finite31AnalyticCache133
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N133
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_78_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 55 Cache133.coefficients Cache133.words=true := by decide +kernel
theorem rect_78_55 : (row 0).Rect 78 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 55
    (by decide) (by decide) (by decide) Cache133.coefficients Cache133.words
    Cache133.coefficients_checked Cache133.words_checked check_78_55
theorem check_77_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 56 Cache133.coefficients Cache133.words=true := by decide +kernel
theorem rect_77_56 : (row 0).Rect 77 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 56
    (by decide) (by decide) (by decide) Cache133.coefficients Cache133.words
    Cache133.coefficients_checked Cache133.words_checked check_77_56
theorem check_76_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 57 Cache133.coefficients Cache133.words=true := by decide +kernel
theorem rect_76_57 : (row 0).Rect 76 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 57
    (by decide) (by decide) (by decide) Cache133.coefficients Cache133.words
    Cache133.coefficients_checked Cache133.words_checked check_76_57
theorem check_75_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 58 Cache133.coefficients Cache133.words=true := by decide +kernel
theorem rect_75_58 : (row 0).Rect 75 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 58
    (by decide) (by decide) (by decide) Cache133.coefficients Cache133.words
    Cache133.coefficients_checked Cache133.words_checked check_75_58
theorem check_74_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 59 Cache133.coefficients Cache133.words=true := by decide +kernel
theorem rect_74_59 : (row 0).Rect 74 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 59
    (by decide) (by decide) (by decide) Cache133.coefficients Cache133.words
    Cache133.coefficients_checked Cache133.words_checked check_74_59
end Strichartz.Med.Finite31.Row00N133
