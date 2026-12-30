module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache152
import all Strichartz.Finite31AnalyticCache152
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N152
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_88_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 88 64 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_88_64 : (row 0).Rect 88 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 88 64
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_88_64
theorem check_87_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 65 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_87_65 : (row 0).Rect 87 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 65
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_87_65
theorem check_86_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 66 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_86_66 : (row 0).Rect 86 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 66
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_86_66
theorem check_85_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 67 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_85_67 : (row 0).Rect 85 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 67
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_85_67
theorem check_84_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 68 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_84_68 : (row 0).Rect 84 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 68
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_84_68
theorem check_83_69 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 69 Cache152.coefficients Cache152.words=true := by decide +kernel
theorem rect_83_69 : (row 0).Rect 83 69 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 69
    (by decide) (by decide) (by decide) Cache152.coefficients Cache152.words
    Cache152.coefficients_checked Cache152.words_checked check_83_69
end Strichartz.Med.Finite31.Row00N152
