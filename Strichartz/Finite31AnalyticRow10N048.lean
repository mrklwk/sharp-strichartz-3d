module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache048
import all Strichartz.Finite31AnalyticCache048
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N048
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_30_18 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 18 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_30_18 : (row 10).Rect 30 18 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 18
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_30_18
theorem check_29_19 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 19 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_29_19 : (row 10).Rect 29 19 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 19
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_29_19
theorem check_28_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 20 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_28_20 : (row 10).Rect 28 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 20
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_28_20
theorem check_27_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 21 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_27_21 : (row 10).Rect 27 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 21
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_27_21
theorem check_26_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 26 22 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_26_22 : (row 10).Rect 26 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 26 22
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_26_22
theorem check_25_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 25 23 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_25_23 : (row 10).Rect 25 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 25 23
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_25_23
theorem check_24_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 24 24 Cache048.coefficients Cache048.words=true := by decide +kernel
theorem rect_24_24 : (row 10).Rect 24 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 24 24
    (by decide) (by decide) (by decide) Cache048.coefficients Cache048.words
    Cache048.coefficients_checked Cache048.words_checked check_24_24
end Strichartz.Med.Finite31.Row10N048
