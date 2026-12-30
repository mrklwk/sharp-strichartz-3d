module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache054
import all Strichartz.Finite31AnalyticCache054
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N054
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_34_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 20 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_34_20 : (row 10).Rect 34 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 20
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_34_20
theorem check_33_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 21 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_33_21 : (row 10).Rect 33 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 21
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_33_21
theorem check_32_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 22 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_32_22 : (row 10).Rect 32 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 22
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_32_22
theorem check_31_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 23 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_31_23 : (row 10).Rect 31 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 23
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_31_23
theorem check_30_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 24 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_30_24 : (row 10).Rect 30 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 24
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_30_24
theorem check_29_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 25 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_29_25 : (row 10).Rect 29 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 25
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_29_25
theorem check_28_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 26 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_28_26 : (row 10).Rect 28 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 26
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_28_26
theorem check_27_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 27 Cache054.coefficients Cache054.words=true := by decide +kernel
theorem rect_27_27 : (row 10).Rect 27 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 27
    (by decide) (by decide) (by decide) Cache054.coefficients Cache054.words
    Cache054.coefficients_checked Cache054.words_checked check_27_27
end Strichartz.Med.Finite31.Row10N054
