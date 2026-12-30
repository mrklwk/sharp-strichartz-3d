module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache150
import all Strichartz.Finite31AnalyticCache150
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N150
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_87_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 87 63 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_87_63 : (row 0).Rect 87 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 87 63
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_87_63
theorem check_86_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 64 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_86_64 : (row 0).Rect 86 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 64
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_86_64
theorem check_85_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 65 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_85_65 : (row 0).Rect 85 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 65
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_85_65
theorem check_84_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 66 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_84_66 : (row 0).Rect 84 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 66
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_84_66
theorem check_83_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 67 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_83_67 : (row 0).Rect 83 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 67
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_83_67
theorem check_82_68 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 68 Cache150.coefficients Cache150.words=true := by decide +kernel
theorem rect_82_68 : (row 0).Rect 82 68 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 68
    (by decide) (by decide) (by decide) Cache150.coefficients Cache150.words
    Cache150.coefficients_checked Cache150.words_checked check_82_68
end Strichartz.Med.Finite31.Row00N150
