module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache049
import all Strichartz.Finite31AnalyticCache049
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N049
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_31_18 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 18 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_31_18 : (row 10).Rect 31 18 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 18
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_31_18
theorem check_30_19 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 19 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_30_19 : (row 10).Rect 30 19 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 19
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_30_19
theorem check_29_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 20 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_29_20 : (row 10).Rect 29 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 20
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_29_20
theorem check_28_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 21 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_28_21 : (row 10).Rect 28 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 21
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_28_21
theorem check_27_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 22 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_27_22 : (row 10).Rect 27 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 22
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_27_22
theorem check_26_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 26 23 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_26_23 : (row 10).Rect 26 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 26 23
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_26_23
theorem check_25_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 25 24 Cache049.coefficients Cache049.words=true := by decide +kernel
theorem rect_25_24 : (row 10).Rect 25 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 25 24
    (by decide) (by decide) (by decide) Cache049.coefficients Cache049.words
    Cache049.coefficients_checked Cache049.words_checked check_25_24
end Strichartz.Med.Finite31.Row10N049
