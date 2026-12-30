module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache197
import all Strichartz.Finite31AnalyticCache197
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N197
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_112_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 85 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_112_85 : (row 0).Rect 112 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 85
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_112_85
theorem check_111_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 86 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_111_86 : (row 0).Rect 111 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 86
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_111_86
theorem check_110_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 87 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_110_87 : (row 0).Rect 110 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 87
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_110_87
theorem check_109_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 88 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_109_88 : (row 0).Rect 109 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 88
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_109_88
theorem check_108_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 89 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_108_89 : (row 0).Rect 108 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 89
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_108_89
theorem check_107_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 90 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_107_90 : (row 0).Rect 107 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 90
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_107_90
theorem check_106_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 91 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_106_91 : (row 0).Rect 106 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 91
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_106_91
theorem check_105_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 92 Cache197.coefficients Cache197.words=true := by decide +kernel
theorem rect_105_92 : (row 0).Rect 105 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 92
    (by decide) (by decide) (by decide) Cache197.coefficients Cache197.words
    Cache197.coefficients_checked Cache197.words_checked check_105_92
end Strichartz.Med.Finite31.Row00N197
