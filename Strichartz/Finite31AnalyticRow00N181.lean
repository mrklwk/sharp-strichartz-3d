module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache181
import all Strichartz.Finite31AnalyticCache181
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N181
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_103_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 103 78 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_103_78 : (row 0).Rect 103 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 103 78
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_103_78
theorem check_102_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 79 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_102_79 : (row 0).Rect 102 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 79
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_102_79
theorem check_101_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 80 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_101_80 : (row 0).Rect 101 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 80
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_101_80
theorem check_100_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 81 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_100_81 : (row 0).Rect 100 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 81
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_100_81
theorem check_99_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 82 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_99_82 : (row 0).Rect 99 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 82
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_99_82
theorem check_98_83 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 83 Cache181.coefficients Cache181.words=true := by decide +kernel
theorem rect_98_83 : (row 0).Rect 98 83 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 83
    (by decide) (by decide) (by decide) Cache181.coefficients Cache181.words
    Cache181.coefficients_checked Cache181.words_checked check_98_83
end Strichartz.Med.Finite31.Row00N181
