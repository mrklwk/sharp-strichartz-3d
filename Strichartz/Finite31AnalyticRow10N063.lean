module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache063
import all Strichartz.Finite31AnalyticCache063
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N063
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_39_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 24 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_39_24 : (row 10).Rect 39 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 24
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_39_24
theorem check_38_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 25 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_38_25 : (row 10).Rect 38 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 25
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_38_25
theorem check_37_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 26 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_37_26 : (row 10).Rect 37 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 26
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_37_26
theorem check_36_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 27 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_36_27 : (row 10).Rect 36 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 27
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_36_27
theorem check_35_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 28 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_35_28 : (row 10).Rect 35 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 28
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_35_28
theorem check_34_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 29 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_34_29 : (row 10).Rect 34 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 29
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_34_29
theorem check_33_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 30 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_33_30 : (row 10).Rect 33 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 30
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_33_30
theorem check_32_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 31 Cache063.coefficients Cache063.words=true := by decide +kernel
theorem rect_32_31 : (row 10).Rect 32 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 31
    (by decide) (by decide) (by decide) Cache063.coefficients Cache063.words
    Cache063.coefficients_checked Cache063.words_checked check_32_31
end Strichartz.Med.Finite31.Row10N063
