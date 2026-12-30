module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache050
import all Strichartz.Finite31AnalyticCache050
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N050
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_32_18 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 18 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_32_18 : (row 10).Rect 32 18 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 18
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_32_18
theorem check_31_19 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 19 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_31_19 : (row 10).Rect 31 19 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 19
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_31_19
theorem check_30_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 20 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_30_20 : (row 10).Rect 30 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 20
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_30_20
theorem check_29_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 21 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_29_21 : (row 10).Rect 29 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 21
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_29_21
theorem check_28_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 22 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_28_22 : (row 10).Rect 28 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 22
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_28_22
theorem check_27_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 23 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_27_23 : (row 10).Rect 27 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 23
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_27_23
theorem check_26_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 26 24 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_26_24 : (row 10).Rect 26 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 26 24
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_26_24
theorem check_25_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 25 25 Cache050.coefficients Cache050.words=true := by decide +kernel
theorem rect_25_25 : (row 10).Rect 25 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 25 25
    (by decide) (by decide) (by decide) Cache050.coefficients Cache050.words
    Cache050.coefficients_checked Cache050.words_checked check_25_25
end Strichartz.Med.Finite31.Row10N050
