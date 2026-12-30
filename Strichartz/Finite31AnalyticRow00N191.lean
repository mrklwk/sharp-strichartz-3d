module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache191
import all Strichartz.Finite31AnalyticCache191
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N191
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_109_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 82 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_109_82 : (row 0).Rect 109 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 82
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_109_82
theorem check_108_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 83 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_108_83 : (row 0).Rect 108 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 83
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_108_83
theorem check_107_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 84 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_107_84 : (row 0).Rect 107 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 84
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_107_84
theorem check_106_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 85 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_106_85 : (row 0).Rect 106 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 85
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_106_85
theorem check_105_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 86 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_105_86 : (row 0).Rect 105 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 86
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_105_86
theorem check_104_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 87 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_104_87 : (row 0).Rect 104 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 87
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_104_87
theorem check_103_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 88 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_103_88 : (row 0).Rect 103 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 88
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_103_88
theorem check_102_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 89 Cache191.coefficients Cache191.words=true := by decide +kernel
theorem rect_102_89 : (row 0).Rect 102 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 89
    (by decide) (by decide) (by decide) Cache191.coefficients Cache191.words
    Cache191.coefficients_checked Cache191.words_checked check_102_89
end Strichartz.Med.Finite31.Row00N191
