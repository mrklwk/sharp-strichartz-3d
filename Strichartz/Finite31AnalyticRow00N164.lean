module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache164
import all Strichartz.Finite31AnalyticCache164
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N164
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_94_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 70 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_94_70 : (row 0).Rect 94 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 70
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_94_70
theorem check_93_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 71 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_93_71 : (row 0).Rect 93 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 71
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_93_71
theorem check_92_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 72 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_92_72 : (row 0).Rect 92 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 72
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_92_72
theorem check_91_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 73 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_91_73 : (row 0).Rect 91 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 73
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_91_73
theorem check_90_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 74 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_90_74 : (row 0).Rect 90 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 74
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_90_74
theorem check_89_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 89 75 Cache164.coefficients Cache164.words=true := by decide +kernel
theorem rect_89_75 : (row 0).Rect 89 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 89 75
    (by decide) (by decide) (by decide) Cache164.coefficients Cache164.words
    Cache164.coefficients_checked Cache164.words_checked check_89_75
end Strichartz.Med.Finite31.Row00N164
