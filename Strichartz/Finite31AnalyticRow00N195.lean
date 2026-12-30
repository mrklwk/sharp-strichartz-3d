module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache195
import all Strichartz.Finite31AnalyticCache195
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N195
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_111_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 84 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_111_84 : (row 0).Rect 111 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 84
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_111_84
theorem check_110_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 85 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_110_85 : (row 0).Rect 110 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 85
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_110_85
theorem check_109_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 86 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_109_86 : (row 0).Rect 109 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 86
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_109_86
theorem check_108_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 87 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_108_87 : (row 0).Rect 108 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 87
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_108_87
theorem check_107_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 88 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_107_88 : (row 0).Rect 107 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 88
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_107_88
theorem check_106_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 89 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_106_89 : (row 0).Rect 106 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 89
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_106_89
theorem check_105_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 90 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_105_90 : (row 0).Rect 105 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 90
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_105_90
theorem check_104_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 91 Cache195.coefficients Cache195.words=true := by decide +kernel
theorem rect_104_91 : (row 0).Rect 104 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 91
    (by decide) (by decide) (by decide) Cache195.coefficients Cache195.words
    Cache195.coefficients_checked Cache195.words_checked check_104_91
end Strichartz.Med.Finite31.Row00N195
