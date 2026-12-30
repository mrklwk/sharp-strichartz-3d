module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache204
import all Strichartz.Finite31AnalyticCache204
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N204
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_116_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 116 88 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_116_88 : (row 0).Rect 116 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 116 88
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_116_88
theorem check_115_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 89 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_115_89 : (row 0).Rect 115 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 89
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_115_89
theorem check_114_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 90 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_114_90 : (row 0).Rect 114 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 90
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_114_90
theorem check_113_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 91 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_113_91 : (row 0).Rect 113 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 91
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_113_91
theorem check_112_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 92 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_112_92 : (row 0).Rect 112 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 92
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_112_92
theorem check_111_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 93 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_111_93 : (row 0).Rect 111 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 93
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_111_93
theorem check_110_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 94 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_110_94 : (row 0).Rect 110 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 94
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_110_94
theorem check_109_95 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 95 Cache204.coefficients Cache204.words=true := by decide +kernel
theorem rect_109_95 : (row 0).Rect 109 95 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 95
    (by decide) (by decide) (by decide) Cache204.coefficients Cache204.words
    Cache204.coefficients_checked Cache204.words_checked check_109_95
end Strichartz.Med.Finite31.Row00N204
