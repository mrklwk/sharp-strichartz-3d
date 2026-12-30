module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache196
import all Strichartz.Finite31AnalyticCache196
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N196
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_111_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 85 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_111_85 : (row 0).Rect 111 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 85
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_111_85
theorem check_110_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 86 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_110_86 : (row 0).Rect 110 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 86
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_110_86
theorem check_109_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 87 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_109_87 : (row 0).Rect 109 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 87
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_109_87
theorem check_108_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 88 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_108_88 : (row 0).Rect 108 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 88
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_108_88
theorem check_107_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 89 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_107_89 : (row 0).Rect 107 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 89
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_107_89
theorem check_106_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 90 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_106_90 : (row 0).Rect 106 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 90
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_106_90
theorem check_105_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 91 Cache196.coefficients Cache196.words=true := by decide +kernel
theorem rect_105_91 : (row 0).Rect 105 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 91
    (by decide) (by decide) (by decide) Cache196.coefficients Cache196.words
    Cache196.coefficients_checked Cache196.words_checked check_105_91
end Strichartz.Med.Finite31.Row00N196
