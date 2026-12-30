module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache070
import all Strichartz.Finite31AnalyticCache070
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N070
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_43_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 27 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_43_27 : (row 10).Rect 43 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 27
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_43_27
theorem check_42_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 28 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_42_28 : (row 10).Rect 42 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 28
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_42_28
theorem check_41_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 29 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_41_29 : (row 10).Rect 41 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 29
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_41_29
theorem check_40_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 30 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_40_30 : (row 10).Rect 40 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 30
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_40_30
theorem check_39_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 31 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_39_31 : (row 10).Rect 39 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 31
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_39_31
theorem check_38_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 32 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_38_32 : (row 10).Rect 38 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 32
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_38_32
theorem check_37_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 33 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_37_33 : (row 10).Rect 37 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 33
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_37_33
theorem check_36_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 34 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_36_34 : (row 10).Rect 36 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 34
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_36_34
theorem check_35_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 35 Cache070.coefficients Cache070.words=true := by decide +kernel
theorem rect_35_35 : (row 10).Rect 35 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 35
    (by decide) (by decide) (by decide) Cache070.coefficients Cache070.words
    Cache070.coefficients_checked Cache070.words_checked check_35_35
end Strichartz.Med.Finite31.Row10N070
