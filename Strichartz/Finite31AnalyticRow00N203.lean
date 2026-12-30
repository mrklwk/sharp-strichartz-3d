module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache203
import all Strichartz.Finite31AnalyticCache203
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N203
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_115_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 88 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_115_88 : (row 0).Rect 115 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 88
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_115_88
theorem check_114_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 89 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_114_89 : (row 0).Rect 114 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 89
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_114_89
theorem check_113_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 90 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_113_90 : (row 0).Rect 113 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 90
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_113_90
theorem check_112_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 91 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_112_91 : (row 0).Rect 112 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 91
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_112_91
theorem check_111_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 92 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_111_92 : (row 0).Rect 111 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 92
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_111_92
theorem check_110_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 93 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_110_93 : (row 0).Rect 110 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 93
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_110_93
theorem check_109_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 94 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_109_94 : (row 0).Rect 109 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 94
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_109_94
theorem check_108_95 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 95 Cache203.coefficients Cache203.words=true := by decide +kernel
theorem rect_108_95 : (row 0).Rect 108 95 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 95
    (by decide) (by decide) (by decide) Cache203.coefficients Cache203.words
    Cache203.coefficients_checked Cache203.words_checked check_108_95
end Strichartz.Med.Finite31.Row00N203
