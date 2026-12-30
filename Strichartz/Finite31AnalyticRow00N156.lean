module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache156
import all Strichartz.Finite31AnalyticCache156
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N156
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_90_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 66 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_90_66 : (row 0).Rect 90 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 66
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_90_66
theorem check_89_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 67 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_89_67 : (row 0).Rect 89 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 67
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_89_67
theorem check_88_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 68 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_88_68 : (row 0).Rect 88 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 68
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_88_68
theorem check_87_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 69 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_87_69 : (row 0).Rect 87 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 69
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_87_69
theorem check_86_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 70 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_86_70 : (row 0).Rect 86 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 70
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_86_70
theorem check_85_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 71 Cache156.coefficients Cache156.words=true := by decide +kernel
theorem rect_85_71 : (row 0).Rect 85 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 71
    (by decide) (by decide) (by decide) Cache156.coefficients Cache156.words
    Cache156.coefficients_checked Cache156.words_checked check_85_71
end Strichartz.Med.Finite31.Row00N156
