module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache060
import all Strichartz.Finite31AnalyticCache060
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N060
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_37_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 23 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_37_23 : (row 10).Rect 37 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 23
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_37_23
theorem check_36_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 24 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_36_24 : (row 10).Rect 36 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 24
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_36_24
theorem check_35_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 25 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_35_25 : (row 10).Rect 35 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 25
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_35_25
theorem check_34_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 26 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_34_26 : (row 10).Rect 34 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 26
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_34_26
theorem check_33_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 27 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_33_27 : (row 10).Rect 33 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 27
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_33_27
theorem check_32_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 28 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_32_28 : (row 10).Rect 32 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 28
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_32_28
theorem check_31_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 29 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_31_29 : (row 10).Rect 31 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 29
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_31_29
theorem check_30_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 30 Cache060.coefficients Cache060.words=true := by decide +kernel
theorem rect_30_30 : (row 10).Rect 30 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 30
    (by decide) (by decide) (by decide) Cache060.coefficients Cache060.words
    Cache060.coefficients_checked Cache060.words_checked check_30_30
end Strichartz.Med.Finite31.Row10N060
