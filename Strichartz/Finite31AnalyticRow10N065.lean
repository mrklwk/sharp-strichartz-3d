module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache065
import all Strichartz.Finite31AnalyticCache065
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N065
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_40_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 25 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_40_25 : (row 10).Rect 40 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 25
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_40_25
theorem check_39_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 26 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_39_26 : (row 10).Rect 39 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 26
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_39_26
theorem check_38_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 27 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_38_27 : (row 10).Rect 38 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 27
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_38_27
theorem check_37_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 28 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_37_28 : (row 10).Rect 37 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 28
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_37_28
theorem check_36_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 29 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_36_29 : (row 10).Rect 36 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 29
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_36_29
theorem check_35_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 30 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_35_30 : (row 10).Rect 35 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 30
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_35_30
theorem check_34_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 31 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_34_31 : (row 10).Rect 34 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 31
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_34_31
theorem check_33_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 32 Cache065.coefficients Cache065.words=true := by decide +kernel
theorem rect_33_32 : (row 10).Rect 33 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 32
    (by decide) (by decide) (by decide) Cache065.coefficients Cache065.words
    Cache065.coefficients_checked Cache065.words_checked check_33_32
end Strichartz.Med.Finite31.Row10N065
