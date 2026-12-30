module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache155
import all Strichartz.Finite31AnalyticCache155
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N155
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_89_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 66 Cache155.coefficients Cache155.words=true := by decide +kernel
theorem rect_89_66 : (row 0).Rect 89 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 66
    (by decide) (by decide) (by decide) Cache155.coefficients Cache155.words
    Cache155.coefficients_checked Cache155.words_checked check_89_66
theorem check_88_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 67 Cache155.coefficients Cache155.words=true := by decide +kernel
theorem rect_88_67 : (row 0).Rect 88 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 67
    (by decide) (by decide) (by decide) Cache155.coefficients Cache155.words
    Cache155.coefficients_checked Cache155.words_checked check_88_67
theorem check_87_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 68 Cache155.coefficients Cache155.words=true := by decide +kernel
theorem rect_87_68 : (row 0).Rect 87 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 68
    (by decide) (by decide) (by decide) Cache155.coefficients Cache155.words
    Cache155.coefficients_checked Cache155.words_checked check_87_68
theorem check_86_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 69 Cache155.coefficients Cache155.words=true := by decide +kernel
theorem rect_86_69 : (row 0).Rect 86 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 69
    (by decide) (by decide) (by decide) Cache155.coefficients Cache155.words
    Cache155.coefficients_checked Cache155.words_checked check_86_69
theorem check_85_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 70 Cache155.coefficients Cache155.words=true := by decide +kernel
theorem rect_85_70 : (row 0).Rect 85 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 70
    (by decide) (by decide) (by decide) Cache155.coefficients Cache155.words
    Cache155.coefficients_checked Cache155.words_checked check_85_70
end Strichartz.Med.Finite31.Row00N155
