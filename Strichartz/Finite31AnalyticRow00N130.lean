module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache130
import all Strichartz.Finite31AnalyticCache130
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N130
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_76_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 54 Cache130.coefficients Cache130.words=true := by decide +kernel
theorem rect_76_54 : (row 0).Rect 76 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 54
    (by decide) (by decide) (by decide) Cache130.coefficients Cache130.words
    Cache130.coefficients_checked Cache130.words_checked check_76_54
theorem check_75_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 55 Cache130.coefficients Cache130.words=true := by decide +kernel
theorem rect_75_55 : (row 0).Rect 75 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 55
    (by decide) (by decide) (by decide) Cache130.coefficients Cache130.words
    Cache130.coefficients_checked Cache130.words_checked check_75_55
theorem check_74_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 56 Cache130.coefficients Cache130.words=true := by decide +kernel
theorem rect_74_56 : (row 0).Rect 74 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 56
    (by decide) (by decide) (by decide) Cache130.coefficients Cache130.words
    Cache130.coefficients_checked Cache130.words_checked check_74_56
theorem check_73_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 57 Cache130.coefficients Cache130.words=true := by decide +kernel
theorem rect_73_57 : (row 0).Rect 73 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 57
    (by decide) (by decide) (by decide) Cache130.coefficients Cache130.words
    Cache130.coefficients_checked Cache130.words_checked check_73_57
theorem check_72_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 58 Cache130.coefficients Cache130.words=true := by decide +kernel
theorem rect_72_58 : (row 0).Rect 72 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 58
    (by decide) (by decide) (by decide) Cache130.coefficients Cache130.words
    Cache130.coefficients_checked Cache130.words_checked check_72_58
end Strichartz.Med.Finite31.Row00N130
