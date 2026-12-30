module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache151
import all Strichartz.Finite31AnalyticCache151
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N151
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_87_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 64 Cache151.coefficients Cache151.words=true := by decide +kernel
theorem rect_87_64 : (row 0).Rect 87 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 64
    (by decide) (by decide) (by decide) Cache151.coefficients Cache151.words
    Cache151.coefficients_checked Cache151.words_checked check_87_64
theorem check_86_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 65 Cache151.coefficients Cache151.words=true := by decide +kernel
theorem rect_86_65 : (row 0).Rect 86 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 65
    (by decide) (by decide) (by decide) Cache151.coefficients Cache151.words
    Cache151.coefficients_checked Cache151.words_checked check_86_65
theorem check_85_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 66 Cache151.coefficients Cache151.words=true := by decide +kernel
theorem rect_85_66 : (row 0).Rect 85 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 66
    (by decide) (by decide) (by decide) Cache151.coefficients Cache151.words
    Cache151.coefficients_checked Cache151.words_checked check_85_66
theorem check_84_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 67 Cache151.coefficients Cache151.words=true := by decide +kernel
theorem rect_84_67 : (row 0).Rect 84 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 67
    (by decide) (by decide) (by decide) Cache151.coefficients Cache151.words
    Cache151.coefficients_checked Cache151.words_checked check_84_67
theorem check_83_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 68 Cache151.coefficients Cache151.words=true := by decide +kernel
theorem rect_83_68 : (row 0).Rect 83 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 68
    (by decide) (by decide) (by decide) Cache151.coefficients Cache151.words
    Cache151.coefficients_checked Cache151.words_checked check_83_68
end Strichartz.Med.Finite31.Row00N151
