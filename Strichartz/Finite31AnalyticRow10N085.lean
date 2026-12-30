module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache085
import all Strichartz.Finite31AnalyticCache085
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N085
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_51_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 34 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_51_34 : (row 10).Rect 51 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 34
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_51_34
theorem check_50_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 35 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_50_35 : (row 10).Rect 50 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 35
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_50_35
theorem check_49_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 36 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_49_36 : (row 10).Rect 49 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 36
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_49_36
theorem check_48_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 37 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_48_37 : (row 10).Rect 48 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 37
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_48_37
theorem check_47_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 38 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_47_38 : (row 10).Rect 47 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 38
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_47_38
theorem check_46_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 39 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_46_39 : (row 10).Rect 46 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 39
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_46_39
theorem check_45_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 40 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_45_40 : (row 10).Rect 45 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 40
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_45_40
theorem check_44_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 41 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_44_41 : (row 10).Rect 44 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 41
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_44_41
theorem check_43_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 42 Cache085.coefficients Cache085.words=true := by decide +kernel
theorem rect_43_42 : (row 10).Rect 43 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 42
    (by decide) (by decide) (by decide) Cache085.coefficients Cache085.words
    Cache085.coefficients_checked Cache085.words_checked check_43_42
end Strichartz.Med.Finite31.Row10N085
