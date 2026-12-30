module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache161
import all Strichartz.Finite31AnalyticCache161
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N161
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_93_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 68 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_93_68 : (row 0).Rect 93 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 68
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_93_68
theorem check_92_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 69 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_92_69 : (row 0).Rect 92 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 69
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_92_69
theorem check_91_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 70 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_91_70 : (row 0).Rect 91 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 70
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_91_70
theorem check_90_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 71 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_90_71 : (row 0).Rect 90 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 71
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_90_71
theorem check_89_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 72 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_89_72 : (row 0).Rect 89 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 72
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_89_72
theorem check_88_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 73 Cache161.coefficients Cache161.words=true := by decide +kernel
theorem rect_88_73 : (row 0).Rect 88 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 73
    (by decide) (by decide) (by decide) Cache161.coefficients Cache161.words
    Cache161.coefficients_checked Cache161.words_checked check_88_73
end Strichartz.Med.Finite31.Row00N161
