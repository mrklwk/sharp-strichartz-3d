module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache183
import all Strichartz.Finite31AnalyticCache183
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N183
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_105_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 78 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_105_78 : (row 0).Rect 105 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 78
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_105_78
theorem check_104_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 79 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_104_79 : (row 0).Rect 104 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 79
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_104_79
theorem check_103_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 80 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_103_80 : (row 0).Rect 103 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 80
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_103_80
theorem check_102_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 81 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_102_81 : (row 0).Rect 102 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 81
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_102_81
theorem check_101_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 82 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_101_82 : (row 0).Rect 101 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 82
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_101_82
theorem check_100_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 83 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_100_83 : (row 0).Rect 100 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 83
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_100_83
theorem check_99_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 84 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_99_84 : (row 0).Rect 99 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 84
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_99_84
theorem check_98_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 85 Cache183.coefficients Cache183.words=true := by decide +kernel
theorem rect_98_85 : (row 0).Rect 98 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 85
    (by decide) (by decide) (by decide) Cache183.coefficients Cache183.words
    Cache183.coefficients_checked Cache183.words_checked check_98_85
end Strichartz.Med.Finite31.Row00N183
