module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache061
import all Strichartz.Finite31AnalyticCache061
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N061
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_38_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 23 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_38_23 : (row 10).Rect 38 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 23
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_38_23
theorem check_37_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 24 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_37_24 : (row 10).Rect 37 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 24
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_37_24
theorem check_36_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 25 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_36_25 : (row 10).Rect 36 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 25
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_36_25
theorem check_35_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 26 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_35_26 : (row 10).Rect 35 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 26
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_35_26
theorem check_34_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 27 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_34_27 : (row 10).Rect 34 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 27
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_34_27
theorem check_33_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 28 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_33_28 : (row 10).Rect 33 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 28
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_33_28
theorem check_32_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 29 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_32_29 : (row 10).Rect 32 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 29
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_32_29
theorem check_31_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 30 Cache061.coefficients Cache061.words=true := by decide +kernel
theorem rect_31_30 : (row 10).Rect 31 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 30
    (by decide) (by decide) (by decide) Cache061.coefficients Cache061.words
    Cache061.coefficients_checked Cache061.words_checked check_31_30
end Strichartz.Med.Finite31.Row10N061
