module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache064
import all Strichartz.Finite31AnalyticCache064
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N064
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_39_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 25 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_39_25 : (row 10).Rect 39 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 25
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_39_25
theorem check_38_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 26 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_38_26 : (row 10).Rect 38 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 26
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_38_26
theorem check_37_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 27 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_37_27 : (row 10).Rect 37 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 27
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_37_27
theorem check_36_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 28 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_36_28 : (row 10).Rect 36 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 28
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_36_28
theorem check_35_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 29 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_35_29 : (row 10).Rect 35 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 29
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_35_29
theorem check_34_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 30 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_34_30 : (row 10).Rect 34 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 30
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_34_30
theorem check_33_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 31 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_33_31 : (row 10).Rect 33 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 31
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_33_31
theorem check_32_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 32 Cache064.coefficients Cache064.words=true := by decide +kernel
theorem rect_32_32 : (row 10).Rect 32 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 32
    (by decide) (by decide) (by decide) Cache064.coefficients Cache064.words
    Cache064.coefficients_checked Cache064.words_checked check_32_32
end Strichartz.Med.Finite31.Row10N064
