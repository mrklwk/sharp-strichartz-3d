module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache180
import all Strichartz.Finite31AnalyticCache180
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N180
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_103_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 77 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_103_77 : (row 0).Rect 103 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 77
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_103_77
theorem check_102_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 78 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_102_78 : (row 0).Rect 102 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 78
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_102_78
theorem check_101_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 79 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_101_79 : (row 0).Rect 101 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 79
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_101_79
theorem check_100_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 80 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_100_80 : (row 0).Rect 100 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 80
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_100_80
theorem check_99_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 81 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_99_81 : (row 0).Rect 99 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 81
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_99_81
theorem check_98_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 82 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_98_82 : (row 0).Rect 98 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 82
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_98_82
theorem check_97_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 83 Cache180.coefficients Cache180.words=true := by decide +kernel
theorem rect_97_83 : (row 0).Rect 97 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 83
    (by decide) (by decide) (by decide) Cache180.coefficients Cache180.words
    Cache180.coefficients_checked Cache180.words_checked check_97_83
end Strichartz.Med.Finite31.Row00N180
