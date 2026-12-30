module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache207
import all Strichartz.Finite31AnalyticCache207
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N207
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_117_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 117 90 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_117_90 : (row 0).Rect 117 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 117 90
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_117_90
theorem check_116_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 116 91 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_116_91 : (row 0).Rect 116 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 116 91
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_116_91
theorem check_115_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 92 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_115_92 : (row 0).Rect 115 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 92
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_115_92
theorem check_114_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 93 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_114_93 : (row 0).Rect 114 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 93
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_114_93
theorem check_113_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 94 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_113_94 : (row 0).Rect 113 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 94
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_113_94
theorem check_112_95 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 95 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_112_95 : (row 0).Rect 112 95 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 95
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_112_95
theorem check_111_96 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 96 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_111_96 : (row 0).Rect 111 96 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 96
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_111_96
theorem check_110_97 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 97 Cache207.coefficients Cache207.words=true := by decide +kernel
theorem rect_110_97 : (row 0).Rect 110 97 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 97
    (by decide) (by decide) (by decide) Cache207.coefficients Cache207.words
    Cache207.coefficients_checked Cache207.words_checked check_110_97
end Strichartz.Med.Finite31.Row00N207
