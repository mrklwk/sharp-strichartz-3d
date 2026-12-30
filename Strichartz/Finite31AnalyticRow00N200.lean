module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache200
import all Strichartz.Finite31AnalyticCache200
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N200
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_114_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 86 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_114_86 : (row 0).Rect 114 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 86
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_114_86
theorem check_113_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 87 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_113_87 : (row 0).Rect 113 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 87
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_113_87
theorem check_112_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 88 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_112_88 : (row 0).Rect 112 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 88
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_112_88
theorem check_111_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 89 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_111_89 : (row 0).Rect 111 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 89
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_111_89
theorem check_110_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 90 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_110_90 : (row 0).Rect 110 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 90
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_110_90
theorem check_109_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 91 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_109_91 : (row 0).Rect 109 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 91
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_109_91
theorem check_108_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 92 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_108_92 : (row 0).Rect 108 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 92
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_108_92
theorem check_107_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 93 Cache200.coefficients Cache200.words=true := by decide +kernel
theorem rect_107_93 : (row 0).Rect 107 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 93
    (by decide) (by decide) (by decide) Cache200.coefficients Cache200.words
    Cache200.coefficients_checked Cache200.words_checked check_107_93
end Strichartz.Med.Finite31.Row00N200
