module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache077
import all Strichartz.Finite31AnalyticCache077
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N077
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_47_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 30 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_47_30 : (row 10).Rect 47 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 30
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_47_30
theorem check_46_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 31 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_46_31 : (row 10).Rect 46 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 31
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_46_31
theorem check_45_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 32 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_45_32 : (row 10).Rect 45 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 32
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_45_32
theorem check_44_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 33 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_44_33 : (row 10).Rect 44 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 33
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_44_33
theorem check_43_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 34 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_43_34 : (row 10).Rect 43 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 34
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_43_34
theorem check_42_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 35 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_42_35 : (row 10).Rect 42 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 35
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_42_35
theorem check_41_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 36 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_41_36 : (row 10).Rect 41 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 36
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_41_36
theorem check_40_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 37 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_40_37 : (row 10).Rect 40 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 37
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_40_37
theorem check_39_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 38 Cache077.coefficients Cache077.words=true := by decide +kernel
theorem rect_39_38 : (row 10).Rect 39 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 38
    (by decide) (by decide) (by decide) Cache077.coefficients Cache077.words
    Cache077.coefficients_checked Cache077.words_checked check_39_38
end Strichartz.Med.Finite31.Row10N077
