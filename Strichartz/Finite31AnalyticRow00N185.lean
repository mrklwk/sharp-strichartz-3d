module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache185
import all Strichartz.Finite31AnalyticCache185
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N185
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_106_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 79 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_106_79 : (row 0).Rect 106 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 79
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_106_79
theorem check_105_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 80 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_105_80 : (row 0).Rect 105 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 80
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_105_80
theorem check_104_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 81 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_104_81 : (row 0).Rect 104 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 81
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_104_81
theorem check_103_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 82 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_103_82 : (row 0).Rect 103 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 82
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_103_82
theorem check_102_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 83 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_102_83 : (row 0).Rect 102 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 83
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_102_83
theorem check_101_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 84 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_101_84 : (row 0).Rect 101 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 84
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_101_84
theorem check_100_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 85 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_100_85 : (row 0).Rect 100 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 85
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_100_85
theorem check_99_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 86 Cache185.coefficients Cache185.words=true := by decide +kernel
theorem rect_99_86 : (row 0).Rect 99 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 86
    (by decide) (by decide) (by decide) Cache185.coefficients Cache185.words
    Cache185.coefficients_checked Cache185.words_checked check_99_86
end Strichartz.Med.Finite31.Row00N185
