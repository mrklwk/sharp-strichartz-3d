module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache188
import all Strichartz.Finite31AnalyticCache188
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N188
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_107_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 81 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_107_81 : (row 0).Rect 107 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 81
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_107_81
theorem check_106_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 82 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_106_82 : (row 0).Rect 106 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 82
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_106_82
theorem check_105_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 83 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_105_83 : (row 0).Rect 105 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 83
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_105_83
theorem check_104_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 84 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_104_84 : (row 0).Rect 104 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 84
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_104_84
theorem check_103_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 85 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_103_85 : (row 0).Rect 103 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 85
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_103_85
theorem check_102_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 86 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_102_86 : (row 0).Rect 102 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 86
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_102_86
theorem check_101_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 87 Cache188.coefficients Cache188.words=true := by decide +kernel
theorem rect_101_87 : (row 0).Rect 101 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 87
    (by decide) (by decide) (by decide) Cache188.coefficients Cache188.words
    Cache188.coefficients_checked Cache188.words_checked check_101_87
end Strichartz.Med.Finite31.Row00N188
