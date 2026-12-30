module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache158
import all Strichartz.Finite31AnalyticCache158
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N158
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_91_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 67 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_91_67 : (row 0).Rect 91 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 67
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_91_67
theorem check_90_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 68 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_90_68 : (row 0).Rect 90 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 68
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_90_68
theorem check_89_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 69 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_89_69 : (row 0).Rect 89 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 69
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_89_69
theorem check_88_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 70 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_88_70 : (row 0).Rect 88 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 70
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_88_70
theorem check_87_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 71 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_87_71 : (row 0).Rect 87 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 71
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_87_71
theorem check_86_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 72 Cache158.coefficients Cache158.words=true := by decide +kernel
theorem rect_86_72 : (row 0).Rect 86 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 72
    (by decide) (by decide) (by decide) Cache158.coefficients Cache158.words
    Cache158.coefficients_checked Cache158.words_checked check_86_72
end Strichartz.Med.Finite31.Row00N158
