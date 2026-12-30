module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache205
import all Strichartz.Finite31AnalyticCache205
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N205
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_116_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 116 89 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_116_89 : (row 0).Rect 116 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 116 89
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_116_89
theorem check_115_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 90 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_115_90 : (row 0).Rect 115 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 90
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_115_90
theorem check_114_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 91 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_114_91 : (row 0).Rect 114 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 91
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_114_91
theorem check_113_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 92 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_113_92 : (row 0).Rect 113 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 92
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_113_92
theorem check_112_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 93 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_112_93 : (row 0).Rect 112 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 93
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_112_93
theorem check_111_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 94 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_111_94 : (row 0).Rect 111 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 94
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_111_94
theorem check_110_95 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 95 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_110_95 : (row 0).Rect 110 95 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 95
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_110_95
theorem check_109_96 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 96 Cache205.coefficients Cache205.words=true := by decide +kernel
theorem rect_109_96 : (row 0).Rect 109 96 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 96
    (by decide) (by decide) (by decide) Cache205.coefficients Cache205.words
    Cache205.coefficients_checked Cache205.words_checked check_109_96
end Strichartz.Med.Finite31.Row00N205
