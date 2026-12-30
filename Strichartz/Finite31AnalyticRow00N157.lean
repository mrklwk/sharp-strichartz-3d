module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache157
import all Strichartz.Finite31AnalyticCache157
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N157
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_91_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 66 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_91_66 : (row 0).Rect 91 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 66
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_91_66
theorem check_90_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 67 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_90_67 : (row 0).Rect 90 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 67
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_90_67
theorem check_89_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 68 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_89_68 : (row 0).Rect 89 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 68
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_89_68
theorem check_88_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 69 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_88_69 : (row 0).Rect 88 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 69
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_88_69
theorem check_87_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 70 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_87_70 : (row 0).Rect 87 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 70
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_87_70
theorem check_86_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 71 Cache157.coefficients Cache157.words=true := by decide +kernel
theorem rect_86_71 : (row 0).Rect 86 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 71
    (by decide) (by decide) (by decide) Cache157.coefficients Cache157.words
    Cache157.coefficients_checked Cache157.words_checked check_86_71
end Strichartz.Med.Finite31.Row00N157
