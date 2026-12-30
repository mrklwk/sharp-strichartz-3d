module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache192
import all Strichartz.Finite31AnalyticCache192
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N192
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_109_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 83 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_109_83 : (row 0).Rect 109 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 83
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_109_83
theorem check_108_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 84 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_108_84 : (row 0).Rect 108 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 84
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_108_84
theorem check_107_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 85 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_107_85 : (row 0).Rect 107 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 85
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_107_85
theorem check_106_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 86 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_106_86 : (row 0).Rect 106 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 86
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_106_86
theorem check_105_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 87 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_105_87 : (row 0).Rect 105 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 87
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_105_87
theorem check_104_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 88 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_104_88 : (row 0).Rect 104 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 88
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_104_88
theorem check_103_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 89 Cache192.coefficients Cache192.words=true := by decide +kernel
theorem rect_103_89 : (row 0).Rect 103 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 89
    (by decide) (by decide) (by decide) Cache192.coefficients Cache192.words
    Cache192.coefficients_checked Cache192.words_checked check_103_89
end Strichartz.Med.Finite31.Row00N192
