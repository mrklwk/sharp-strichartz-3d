module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache154
import all Strichartz.Finite31AnalyticCache154
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N154
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_89_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 65 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_89_65 : (row 0).Rect 89 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 65
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_89_65
theorem check_88_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 66 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_88_66 : (row 0).Rect 88 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 66
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_88_66
theorem check_87_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 67 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_87_67 : (row 0).Rect 87 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 67
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_87_67
theorem check_86_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 68 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_86_68 : (row 0).Rect 86 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 68
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_86_68
theorem check_85_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 69 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_85_69 : (row 0).Rect 85 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 69
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_85_69
theorem check_84_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 70 Cache154.coefficients Cache154.words=true := by decide +kernel
theorem rect_84_70 : (row 0).Rect 84 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 70
    (by decide) (by decide) (by decide) Cache154.coefficients Cache154.words
    Cache154.coefficients_checked Cache154.words_checked check_84_70
end Strichartz.Med.Finite31.Row00N154
