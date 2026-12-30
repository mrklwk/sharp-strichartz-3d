module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache128
import all Strichartz.Finite31AnalyticCache128
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N128
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_75_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 53 Cache128.coefficients Cache128.words=true := by decide +kernel
theorem rect_75_53 : (row 0).Rect 75 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 53
    (by decide) (by decide) (by decide) Cache128.coefficients Cache128.words
    Cache128.coefficients_checked Cache128.words_checked check_75_53
theorem check_74_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 54 Cache128.coefficients Cache128.words=true := by decide +kernel
theorem rect_74_54 : (row 0).Rect 74 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 54
    (by decide) (by decide) (by decide) Cache128.coefficients Cache128.words
    Cache128.coefficients_checked Cache128.words_checked check_74_54
theorem check_73_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 55 Cache128.coefficients Cache128.words=true := by decide +kernel
theorem rect_73_55 : (row 0).Rect 73 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 55
    (by decide) (by decide) (by decide) Cache128.coefficients Cache128.words
    Cache128.coefficients_checked Cache128.words_checked check_73_55
theorem check_72_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 56 Cache128.coefficients Cache128.words=true := by decide +kernel
theorem rect_72_56 : (row 0).Rect 72 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 56
    (by decide) (by decide) (by decide) Cache128.coefficients Cache128.words
    Cache128.coefficients_checked Cache128.words_checked check_72_56
theorem check_71_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 57 Cache128.coefficients Cache128.words=true := by decide +kernel
theorem rect_71_57 : (row 0).Rect 71 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 57
    (by decide) (by decide) (by decide) Cache128.coefficients Cache128.words
    Cache128.coefficients_checked Cache128.words_checked check_71_57
end Strichartz.Med.Finite31.Row00N128
