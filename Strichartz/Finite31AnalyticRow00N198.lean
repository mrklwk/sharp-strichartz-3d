module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache198
import all Strichartz.Finite31AnalyticCache198
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N198
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_113_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 85 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_113_85 : (row 0).Rect 113 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 85
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_113_85
theorem check_112_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 86 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_112_86 : (row 0).Rect 112 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 86
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_112_86
theorem check_111_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 87 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_111_87 : (row 0).Rect 111 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 87
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_111_87
theorem check_110_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 88 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_110_88 : (row 0).Rect 110 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 88
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_110_88
theorem check_109_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 89 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_109_89 : (row 0).Rect 109 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 89
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_109_89
theorem check_108_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 90 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_108_90 : (row 0).Rect 108 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 90
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_108_90
theorem check_107_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 91 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_107_91 : (row 0).Rect 107 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 91
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_107_91
theorem check_106_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 92 Cache198.coefficients Cache198.words=true := by decide +kernel
theorem rect_106_92 : (row 0).Rect 106 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 92
    (by decide) (by decide) (by decide) Cache198.coefficients Cache198.words
    Cache198.coefficients_checked Cache198.words_checked check_106_92
end Strichartz.Med.Finite31.Row00N198
