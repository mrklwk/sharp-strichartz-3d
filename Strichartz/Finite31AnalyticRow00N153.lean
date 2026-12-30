module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache153
import all Strichartz.Finite31AnalyticCache153
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N153
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_88_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 65 Cache153.coefficients Cache153.words=true := by decide +kernel
theorem rect_88_65 : (row 0).Rect 88 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 65
    (by decide) (by decide) (by decide) Cache153.coefficients Cache153.words
    Cache153.coefficients_checked Cache153.words_checked check_88_65
theorem check_87_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 66 Cache153.coefficients Cache153.words=true := by decide +kernel
theorem rect_87_66 : (row 0).Rect 87 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 66
    (by decide) (by decide) (by decide) Cache153.coefficients Cache153.words
    Cache153.coefficients_checked Cache153.words_checked check_87_66
theorem check_86_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 67 Cache153.coefficients Cache153.words=true := by decide +kernel
theorem rect_86_67 : (row 0).Rect 86 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 67
    (by decide) (by decide) (by decide) Cache153.coefficients Cache153.words
    Cache153.coefficients_checked Cache153.words_checked check_86_67
theorem check_85_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 68 Cache153.coefficients Cache153.words=true := by decide +kernel
theorem rect_85_68 : (row 0).Rect 85 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 68
    (by decide) (by decide) (by decide) Cache153.coefficients Cache153.words
    Cache153.coefficients_checked Cache153.words_checked check_85_68
theorem check_84_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 69 Cache153.coefficients Cache153.words=true := by decide +kernel
theorem rect_84_69 : (row 0).Rect 84 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 69
    (by decide) (by decide) (by decide) Cache153.coefficients Cache153.words
    Cache153.coefficients_checked Cache153.words_checked check_84_69
end Strichartz.Med.Finite31.Row00N153
