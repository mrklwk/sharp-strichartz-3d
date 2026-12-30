module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache083
import all Strichartz.Finite31AnalyticCache083
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N083
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_50_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 33 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_50_33 : (row 10).Rect 50 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 33
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_50_33
theorem check_49_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 34 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_49_34 : (row 10).Rect 49 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 34
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_49_34
theorem check_48_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 35 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_48_35 : (row 10).Rect 48 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 35
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_48_35
theorem check_47_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 36 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_47_36 : (row 10).Rect 47 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 36
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_47_36
theorem check_46_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 37 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_46_37 : (row 10).Rect 46 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 37
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_46_37
theorem check_45_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 38 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_45_38 : (row 10).Rect 45 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 38
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_45_38
theorem check_44_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 39 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_44_39 : (row 10).Rect 44 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 39
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_44_39
theorem check_43_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 40 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_43_40 : (row 10).Rect 43 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 40
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_43_40
theorem check_42_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 41 Cache083.coefficients Cache083.words=true := by decide +kernel
theorem rect_42_41 : (row 10).Rect 42 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 41
    (by decide) (by decide) (by decide) Cache083.coefficients Cache083.words
    Cache083.coefficients_checked Cache083.words_checked check_42_41
end Strichartz.Med.Finite31.Row10N083
