module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache160
import all Strichartz.Finite31AnalyticCache160
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N160
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_92_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 68 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_92_68 : (row 0).Rect 92 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 68
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_92_68
theorem check_91_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 69 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_91_69 : (row 0).Rect 91 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 69
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_91_69
theorem check_90_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 70 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_90_70 : (row 0).Rect 90 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 70
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_90_70
theorem check_89_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 71 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_89_71 : (row 0).Rect 89 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 71
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_89_71
theorem check_88_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 72 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_88_72 : (row 0).Rect 88 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 72
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_88_72
theorem check_87_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 73 Cache160.coefficients Cache160.words=true := by decide +kernel
theorem rect_87_73 : (row 0).Rect 87 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 73
    (by decide) (by decide) (by decide) Cache160.coefficients Cache160.words
    Cache160.coefficients_checked Cache160.words_checked check_87_73
end Strichartz.Med.Finite31.Row00N160
