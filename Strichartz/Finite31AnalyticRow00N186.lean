module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache186
import all Strichartz.Finite31AnalyticCache186
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N186
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_106_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 106 80 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_106_80 : (row 0).Rect 106 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 106 80
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_106_80
theorem check_105_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 105 81 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_105_81 : (row 0).Rect 105 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 105 81
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_105_81
theorem check_104_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 104 82 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_104_82 : (row 0).Rect 104 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 104 82
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_104_82
theorem check_103_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 83 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_103_83 : (row 0).Rect 103 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 83
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_103_83
theorem check_102_84 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 84 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_102_84 : (row 0).Rect 102 84 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 84
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_102_84
theorem check_101_85 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 85 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_101_85 : (row 0).Rect 101 85 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 85
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_101_85
theorem check_100_86 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 86 Cache186.coefficients Cache186.words=true := by decide +kernel
theorem rect_100_86 : (row 0).Rect 100 86 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 86
    (by decide) (by decide) (by decide) Cache186.coefficients Cache186.words
    Cache186.coefficients_checked Cache186.words_checked check_100_86
end Strichartz.Med.Finite31.Row00N186
