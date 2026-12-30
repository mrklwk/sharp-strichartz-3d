module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache193
import all Strichartz.Finite31AnalyticCache193
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N193
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_110_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 110 83 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_110_83 : (row 0).Rect 110 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 110 83
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_110_83
theorem check_109_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 109 84 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_109_84 : (row 0).Rect 109 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 109 84
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_109_84
theorem check_108_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 108 85 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_108_85 : (row 0).Rect 108 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 108 85
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_108_85
theorem check_107_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 107 86 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_107_86 : (row 0).Rect 107 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 107 86
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_107_86
theorem check_106_87 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 87 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_106_87 : (row 0).Rect 106 87 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 87
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_106_87
theorem check_105_88 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 88 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_105_88 : (row 0).Rect 105 88 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 88
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_105_88
theorem check_104_89 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 89 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_104_89 : (row 0).Rect 104 89 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 89
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_104_89
theorem check_103_90 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 90 Cache193.coefficients Cache193.words=true := by decide +kernel
theorem rect_103_90 : (row 0).Rect 103 90 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 90
    (by decide) (by decide) (by decide) Cache193.coefficients Cache193.words
    Cache193.coefficients_checked Cache193.words_checked check_103_90
end Strichartz.Med.Finite31.Row00N193
