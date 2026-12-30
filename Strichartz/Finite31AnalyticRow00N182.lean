module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache182
import all Strichartz.Finite31AnalyticCache182
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N182
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_104_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 78 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_104_78 : (row 0).Rect 104 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 78
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_104_78
theorem check_103_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 79 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_103_79 : (row 0).Rect 103 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 79
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_103_79
theorem check_102_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 80 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_102_80 : (row 0).Rect 102 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 80
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_102_80
theorem check_101_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 81 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_101_81 : (row 0).Rect 101 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 81
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_101_81
theorem check_100_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 82 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_100_82 : (row 0).Rect 100 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 82
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_100_82
theorem check_99_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 83 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_99_83 : (row 0).Rect 99 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 83
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_99_83
theorem check_98_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 84 Cache182.coefficients Cache182.words=true := by decide +kernel
theorem rect_98_84 : (row 0).Rect 98 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 84
    (by decide) (by decide) (by decide) Cache182.coefficients Cache182.words
    Cache182.coefficients_checked Cache182.words_checked check_98_84
end Strichartz.Med.Finite31.Row00N182
