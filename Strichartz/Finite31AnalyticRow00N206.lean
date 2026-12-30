module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache206
import all Strichartz.Finite31AnalyticCache206
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N206
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_117_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 117 89 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_117_89 : (row 0).Rect 117 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 117 89
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_117_89
theorem check_116_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 116 90 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_116_90 : (row 0).Rect 116 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 116 90
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_116_90
theorem check_115_91 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 115 91 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_115_91 : (row 0).Rect 115 91 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 115 91
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_115_91
theorem check_114_92 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 114 92 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_114_92 : (row 0).Rect 114 92 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 114 92
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_114_92
theorem check_113_93 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 113 93 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_113_93 : (row 0).Rect 113 93 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 113 93
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_113_93
theorem check_112_94 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 112 94 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_112_94 : (row 0).Rect 112 94 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 112 94
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_112_94
theorem check_111_95 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 111 95 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_111_95 : (row 0).Rect 111 95 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 111 95
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_111_95
theorem check_110_96 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 96 Cache206.coefficients Cache206.words=true := by decide +kernel
theorem rect_110_96 : (row 0).Rect 110 96 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 96
    (by decide) (by decide) (by decide) Cache206.coefficients Cache206.words
    Cache206.coefficients_checked Cache206.words_checked check_110_96
end Strichartz.Med.Finite31.Row00N206
