module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache202
import all Strichartz.Finite31AnalyticCache202
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N202
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_115_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 87 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_115_87 : (row 0).Rect 115 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 87
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_115_87
theorem check_114_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 88 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_114_88 : (row 0).Rect 114 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 88
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_114_88
theorem check_113_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 89 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_113_89 : (row 0).Rect 113 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 89
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_113_89
theorem check_112_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 90 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_112_90 : (row 0).Rect 112 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 90
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_112_90
theorem check_111_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 91 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_111_91 : (row 0).Rect 111 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 91
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_111_91
theorem check_110_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 92 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_110_92 : (row 0).Rect 110 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 92
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_110_92
theorem check_109_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 93 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_109_93 : (row 0).Rect 109 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 93
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_109_93
theorem check_108_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 94 Cache202.coefficients Cache202.words=true := by decide +kernel
theorem rect_108_94 : (row 0).Rect 108 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 94
    (by decide) (by decide) (by decide) Cache202.coefficients Cache202.words
    Cache202.coefficients_checked Cache202.words_checked check_108_94
end Strichartz.Med.Finite31.Row00N202
