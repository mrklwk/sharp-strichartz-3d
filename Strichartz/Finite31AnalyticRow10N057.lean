module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache057
import all Strichartz.Finite31AnalyticCache057
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N057
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_36_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 21 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_36_21 : (row 10).Rect 36 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 21
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_36_21
theorem check_35_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 22 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_35_22 : (row 10).Rect 35 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 22
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_35_22
theorem check_34_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 23 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_34_23 : (row 10).Rect 34 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 23
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_34_23
theorem check_33_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 24 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_33_24 : (row 10).Rect 33 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 24
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_33_24
theorem check_32_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 25 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_32_25 : (row 10).Rect 32 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 25
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_32_25
theorem check_31_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 26 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_31_26 : (row 10).Rect 31 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 26
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_31_26
theorem check_30_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 27 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_30_27 : (row 10).Rect 30 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 27
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_30_27
theorem check_29_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 28 Cache057.coefficients Cache057.words=true := by decide +kernel
theorem rect_29_28 : (row 10).Rect 29 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 28
    (by decide) (by decide) (by decide) Cache057.coefficients Cache057.words
    Cache057.coefficients_checked Cache057.words_checked check_29_28
end Strichartz.Med.Finite31.Row10N057
