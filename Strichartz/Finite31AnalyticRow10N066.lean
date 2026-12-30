module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache066
import all Strichartz.Finite31AnalyticCache066
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N066
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_41_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 25 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_41_25 : (row 10).Rect 41 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 25
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_41_25
theorem check_40_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 26 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_40_26 : (row 10).Rect 40 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 26
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_40_26
theorem check_39_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 27 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_39_27 : (row 10).Rect 39 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 27
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_39_27
theorem check_38_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 28 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_38_28 : (row 10).Rect 38 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 28
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_38_28
theorem check_37_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 29 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_37_29 : (row 10).Rect 37 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 29
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_37_29
theorem check_36_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 30 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_36_30 : (row 10).Rect 36 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 30
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_36_30
theorem check_35_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 31 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_35_31 : (row 10).Rect 35 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 31
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_35_31
theorem check_34_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 32 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_34_32 : (row 10).Rect 34 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 32
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_34_32
theorem check_33_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 33 Cache066.coefficients Cache066.words=true := by decide +kernel
theorem rect_33_33 : (row 10).Rect 33 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 33
    (by decide) (by decide) (by decide) Cache066.coefficients Cache066.words
    Cache066.coefficients_checked Cache066.words_checked check_33_33
end Strichartz.Med.Finite31.Row10N066
