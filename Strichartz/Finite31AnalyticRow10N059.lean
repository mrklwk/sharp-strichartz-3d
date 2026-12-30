module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache059
import all Strichartz.Finite31AnalyticCache059
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N059
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_37_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 22 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_37_22 : (row 10).Rect 37 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 22
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_37_22
theorem check_36_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 23 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_36_23 : (row 10).Rect 36 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 23
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_36_23
theorem check_35_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 24 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_35_24 : (row 10).Rect 35 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 24
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_35_24
theorem check_34_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 25 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_34_25 : (row 10).Rect 34 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 25
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_34_25
theorem check_33_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 26 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_33_26 : (row 10).Rect 33 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 26
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_33_26
theorem check_32_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 27 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_32_27 : (row 10).Rect 32 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 27
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_32_27
theorem check_31_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 28 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_31_28 : (row 10).Rect 31 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 28
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_31_28
theorem check_30_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 29 Cache059.coefficients Cache059.words=true := by decide +kernel
theorem rect_30_29 : (row 10).Rect 30 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 29
    (by decide) (by decide) (by decide) Cache059.coefficients Cache059.words
    Cache059.coefficients_checked Cache059.words_checked check_30_29
end Strichartz.Med.Finite31.Row10N059
