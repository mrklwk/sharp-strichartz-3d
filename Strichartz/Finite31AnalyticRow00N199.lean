module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache199
import all Strichartz.Finite31AnalyticCache199
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N199
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_113_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 86 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_113_86 : (row 0).Rect 113 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 86
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_113_86
theorem check_112_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 87 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_112_87 : (row 0).Rect 112 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 87
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_112_87
theorem check_111_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 88 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_111_88 : (row 0).Rect 111 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 88
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_111_88
theorem check_110_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 89 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_110_89 : (row 0).Rect 110 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 89
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_110_89
theorem check_109_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 90 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_109_90 : (row 0).Rect 109 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 90
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_109_90
theorem check_108_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 91 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_108_91 : (row 0).Rect 108 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 91
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_108_91
theorem check_107_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 92 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_107_92 : (row 0).Rect 107 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 92
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_107_92
theorem check_106_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 93 Cache199.coefficients Cache199.words=true := by decide +kernel
theorem rect_106_93 : (row 0).Rect 106 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 93
    (by decide) (by decide) (by decide) Cache199.coefficients Cache199.words
    Cache199.coefficients_checked Cache199.words_checked check_106_93
end Strichartz.Med.Finite31.Row00N199
