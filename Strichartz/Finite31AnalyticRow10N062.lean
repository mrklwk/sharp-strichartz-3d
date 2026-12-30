module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache062
import all Strichartz.Finite31AnalyticCache062
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N062
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_38_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 24 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_38_24 : (row 10).Rect 38 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 24
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_38_24
theorem check_37_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 25 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_37_25 : (row 10).Rect 37 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 25
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_37_25
theorem check_36_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 26 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_36_26 : (row 10).Rect 36 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 26
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_36_26
theorem check_35_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 27 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_35_27 : (row 10).Rect 35 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 27
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_35_27
theorem check_34_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 28 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_34_28 : (row 10).Rect 34 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 28
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_34_28
theorem check_33_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 29 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_33_29 : (row 10).Rect 33 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 29
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_33_29
theorem check_32_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 30 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_32_30 : (row 10).Rect 32 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 30
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_32_30
theorem check_31_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 31 Cache062.coefficients Cache062.words=true := by decide +kernel
theorem rect_31_31 : (row 10).Rect 31 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 31
    (by decide) (by decide) (by decide) Cache062.coefficients Cache062.words
    Cache062.coefficients_checked Cache062.words_checked check_31_31
end Strichartz.Med.Finite31.Row10N062
