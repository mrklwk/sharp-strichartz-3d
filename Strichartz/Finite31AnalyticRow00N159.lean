module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache159
import all Strichartz.Finite31AnalyticCache159
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N159
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_92_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 67 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_92_67 : (row 0).Rect 92 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 67
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_92_67
theorem check_91_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 68 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_91_68 : (row 0).Rect 91 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 68
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_91_68
theorem check_90_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 69 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_90_69 : (row 0).Rect 90 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 69
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_90_69
theorem check_89_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 70 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_89_70 : (row 0).Rect 89 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 70
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_89_70
theorem check_88_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 71 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_88_71 : (row 0).Rect 88 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 71
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_88_71
theorem check_87_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 72 Cache159.coefficients Cache159.words=true := by decide +kernel
theorem rect_87_72 : (row 0).Rect 87 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 72
    (by decide) (by decide) (by decide) Cache159.coefficients Cache159.words
    Cache159.coefficients_checked Cache159.words_checked check_87_72
end Strichartz.Med.Finite31.Row00N159
