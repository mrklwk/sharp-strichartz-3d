module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache163
import all Strichartz.Finite31AnalyticCache163
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N163
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_94_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 69 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_94_69 : (row 0).Rect 94 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 69
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_94_69
theorem check_93_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 70 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_93_70 : (row 0).Rect 93 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 70
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_93_70
theorem check_92_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 71 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_92_71 : (row 0).Rect 92 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 71
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_92_71
theorem check_91_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 72 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_91_72 : (row 0).Rect 91 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 72
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_91_72
theorem check_90_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 73 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_90_73 : (row 0).Rect 90 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 73
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_90_73
theorem check_89_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 74 Cache163.coefficients Cache163.words=true := by decide +kernel
theorem rect_89_74 : (row 0).Rect 89 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 74
    (by decide) (by decide) (by decide) Cache163.coefficients Cache163.words
    Cache163.coefficients_checked Cache163.words_checked check_89_74
end Strichartz.Med.Finite31.Row00N163
