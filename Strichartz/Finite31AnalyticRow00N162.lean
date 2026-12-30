module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache162
import all Strichartz.Finite31AnalyticCache162
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N162
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_93_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 69 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_93_69 : (row 0).Rect 93 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 69
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_93_69
theorem check_92_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 70 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_92_70 : (row 0).Rect 92 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 70
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_92_70
theorem check_91_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 71 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_91_71 : (row 0).Rect 91 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 71
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_91_71
theorem check_90_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 72 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_90_72 : (row 0).Rect 90 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 72
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_90_72
theorem check_89_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 73 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_89_73 : (row 0).Rect 89 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 73
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_89_73
theorem check_88_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 74 Cache162.coefficients Cache162.words=true := by decide +kernel
theorem rect_88_74 : (row 0).Rect 88 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 74
    (by decide) (by decide) (by decide) Cache162.coefficients Cache162.words
    Cache162.coefficients_checked Cache162.words_checked check_88_74
end Strichartz.Med.Finite31.Row00N162
