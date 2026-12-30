module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache053
import all Strichartz.Finite31AnalyticCache053
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N053
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_33_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 20 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_33_20 : (row 10).Rect 33 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 20
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_33_20
theorem check_32_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 21 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_32_21 : (row 10).Rect 32 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 21
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_32_21
theorem check_31_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 22 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_31_22 : (row 10).Rect 31 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 22
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_31_22
theorem check_30_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 23 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_30_23 : (row 10).Rect 30 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 23
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_30_23
theorem check_29_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 24 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_29_24 : (row 10).Rect 29 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 24
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_29_24
theorem check_28_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 25 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_28_25 : (row 10).Rect 28 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 25
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_28_25
theorem check_27_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 26 Cache053.coefficients Cache053.words=true := by decide +kernel
theorem rect_27_26 : (row 10).Rect 27 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 26
    (by decide) (by decide) (by decide) Cache053.coefficients Cache053.words
    Cache053.coefficients_checked Cache053.words_checked check_27_26
end Strichartz.Med.Finite31.Row10N053
