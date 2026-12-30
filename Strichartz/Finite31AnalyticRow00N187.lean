module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache187
import all Strichartz.Finite31AnalyticCache187
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N187
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_107_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 80 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_107_80 : (row 0).Rect 107 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 80
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_107_80
theorem check_106_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 81 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_106_81 : (row 0).Rect 106 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 81
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_106_81
theorem check_105_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 82 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_105_82 : (row 0).Rect 105 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 82
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_105_82
theorem check_104_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 83 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_104_83 : (row 0).Rect 104 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 83
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_104_83
theorem check_103_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 84 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_103_84 : (row 0).Rect 103 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 84
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_103_84
theorem check_102_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 85 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_102_85 : (row 0).Rect 102 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 85
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_102_85
theorem check_101_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 86 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_101_86 : (row 0).Rect 101 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 86
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_101_86
theorem check_100_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 87 Cache187.coefficients Cache187.words=true := by decide +kernel
theorem rect_100_87 : (row 0).Rect 100 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 87
    (by decide) (by decide) (by decide) Cache187.coefficients Cache187.words
    Cache187.coefficients_checked Cache187.words_checked check_100_87
end Strichartz.Med.Finite31.Row00N187
