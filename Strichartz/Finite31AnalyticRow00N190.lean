module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache190
import all Strichartz.Finite31AnalyticCache190
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N190
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_108_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 82 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_108_82 : (row 0).Rect 108 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 82
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_108_82
theorem check_107_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 83 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_107_83 : (row 0).Rect 107 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 83
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_107_83
theorem check_106_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 84 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_106_84 : (row 0).Rect 106 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 84
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_106_84
theorem check_105_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 85 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_105_85 : (row 0).Rect 105 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 85
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_105_85
theorem check_104_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 86 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_104_86 : (row 0).Rect 104 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 86
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_104_86
theorem check_103_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 87 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_103_87 : (row 0).Rect 103 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 87
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_103_87
theorem check_102_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 88 Cache190.coefficients Cache190.words=true := by decide +kernel
theorem rect_102_88 : (row 0).Rect 102 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 88
    (by decide) (by decide) (by decide) Cache190.coefficients Cache190.words
    Cache190.coefficients_checked Cache190.words_checked check_102_88
end Strichartz.Med.Finite31.Row00N190
