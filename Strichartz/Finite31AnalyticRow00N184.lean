module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache184
import all Strichartz.Finite31AnalyticCache184
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N184
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_105_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 79 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_105_79 : (row 0).Rect 105 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 79
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_105_79
theorem check_104_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 80 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_104_80 : (row 0).Rect 104 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 80
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_104_80
theorem check_103_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 81 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_103_81 : (row 0).Rect 103 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 81
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_103_81
theorem check_102_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 82 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_102_82 : (row 0).Rect 102 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 82
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_102_82
theorem check_101_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 83 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_101_83 : (row 0).Rect 101 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 83
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_101_83
theorem check_100_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 84 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_100_84 : (row 0).Rect 100 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 84
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_100_84
theorem check_99_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 85 Cache184.coefficients Cache184.words=true := by decide +kernel
theorem rect_99_85 : (row 0).Rect 99 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 85
    (by decide) (by decide) (by decide) Cache184.coefficients Cache184.words
    Cache184.coefficients_checked Cache184.words_checked check_99_85
end Strichartz.Med.Finite31.Row00N184
