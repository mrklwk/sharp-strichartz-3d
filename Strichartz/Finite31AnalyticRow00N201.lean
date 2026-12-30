module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache201
import all Strichartz.Finite31AnalyticCache201
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N201
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_114_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 87 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_114_87 : (row 0).Rect 114 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 87
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_114_87
theorem check_113_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 88 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_113_88 : (row 0).Rect 113 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 88
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_113_88
theorem check_112_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 89 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_112_89 : (row 0).Rect 112 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 89
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_112_89
theorem check_111_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 90 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_111_90 : (row 0).Rect 111 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 90
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_111_90
theorem check_110_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 91 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_110_91 : (row 0).Rect 110 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 91
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_110_91
theorem check_109_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 92 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_109_92 : (row 0).Rect 109 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 92
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_109_92
theorem check_108_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 93 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_108_93 : (row 0).Rect 108 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 93
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_108_93
theorem check_107_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 94 Cache201.coefficients Cache201.words=true := by decide +kernel
theorem rect_107_94 : (row 0).Rect 107 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 94
    (by decide) (by decide) (by decide) Cache201.coefficients Cache201.words
    Cache201.coefficients_checked Cache201.words_checked check_107_94
end Strichartz.Med.Finite31.Row00N201
