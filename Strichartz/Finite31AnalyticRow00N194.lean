module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache194
import all Strichartz.Finite31AnalyticCache194
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N194
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_110_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 84 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_110_84 : (row 0).Rect 110 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 84
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_110_84
theorem check_109_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 85 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_109_85 : (row 0).Rect 109 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 85
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_109_85
theorem check_108_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 86 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_108_86 : (row 0).Rect 108 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 86
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_108_86
theorem check_107_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 87 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_107_87 : (row 0).Rect 107 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 87
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_107_87
theorem check_106_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 88 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_106_88 : (row 0).Rect 106 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 88
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_106_88
theorem check_105_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 89 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_105_89 : (row 0).Rect 105 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 89
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_105_89
theorem check_104_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 90 Cache194.coefficients Cache194.words=true := by decide +kernel
theorem rect_104_90 : (row 0).Rect 104 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 90
    (by decide) (by decide) (by decide) Cache194.coefficients Cache194.words
    Cache194.coefficients_checked Cache194.words_checked check_104_90
end Strichartz.Med.Finite31.Row00N194
