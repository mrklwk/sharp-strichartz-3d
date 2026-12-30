module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache071
import all Strichartz.Finite31AnalyticCache071
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N071
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_43_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 28 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_43_28 : (row 10).Rect 43 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 28
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_43_28
theorem check_42_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 29 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_42_29 : (row 10).Rect 42 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 29
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_42_29
theorem check_41_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 30 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_41_30 : (row 10).Rect 41 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 30
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_41_30
theorem check_40_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 31 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_40_31 : (row 10).Rect 40 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 31
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_40_31
theorem check_39_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 32 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_39_32 : (row 10).Rect 39 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 32
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_39_32
theorem check_38_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 33 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_38_33 : (row 10).Rect 38 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 33
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_38_33
theorem check_37_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 34 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_37_34 : (row 10).Rect 37 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 34
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_37_34
theorem check_36_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 35 Cache071.coefficients Cache071.words=true := by decide +kernel
theorem rect_36_35 : (row 10).Rect 36 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 35
    (by decide) (by decide) (by decide) Cache071.coefficients Cache071.words
    Cache071.coefficients_checked Cache071.words_checked check_36_35
end Strichartz.Med.Finite31.Row10N071
