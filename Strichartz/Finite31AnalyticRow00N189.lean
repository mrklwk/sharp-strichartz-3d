module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache189
import all Strichartz.Finite31AnalyticCache189
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N189
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_108_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 81 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_108_81 : (row 0).Rect 108 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 81
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_108_81
theorem check_107_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 82 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_107_82 : (row 0).Rect 107 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 82
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_107_82
theorem check_106_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 83 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_106_83 : (row 0).Rect 106 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 83
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_106_83
theorem check_105_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 84 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_105_84 : (row 0).Rect 105 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 84
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_105_84
theorem check_104_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 85 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_104_85 : (row 0).Rect 104 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 85
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_104_85
theorem check_103_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 86 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_103_86 : (row 0).Rect 103 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 86
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_103_86
theorem check_102_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 87 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_102_87 : (row 0).Rect 102 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 87
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_102_87
theorem check_101_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 88 Cache189.coefficients Cache189.words=true := by decide +kernel
theorem rect_101_88 : (row 0).Rect 101 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 88
    (by decide) (by decide) (by decide) Cache189.coefficients Cache189.words
    Cache189.coefficients_checked Cache189.words_checked check_101_88
end Strichartz.Med.Finite31.Row00N189
