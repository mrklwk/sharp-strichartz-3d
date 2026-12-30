module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache084
import all Strichartz.Finite31AnalyticCache084
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N084
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_51_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 33 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_51_33 : (row 10).Rect 51 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 33
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_51_33
theorem check_50_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 34 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_50_34 : (row 10).Rect 50 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 34
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_50_34
theorem check_49_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 35 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_49_35 : (row 10).Rect 49 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 35
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_49_35
theorem check_48_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 36 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_48_36 : (row 10).Rect 48 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 36
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_48_36
theorem check_47_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 37 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_47_37 : (row 10).Rect 47 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 37
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_47_37
theorem check_46_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 38 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_46_38 : (row 10).Rect 46 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 38
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_46_38
theorem check_45_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 39 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_45_39 : (row 10).Rect 45 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 39
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_45_39
theorem check_44_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 40 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_44_40 : (row 10).Rect 44 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 40
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_44_40
theorem check_43_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 41 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_43_41 : (row 10).Rect 43 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 41
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_43_41
theorem check_42_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 42 Cache084.coefficients Cache084.words=true := by decide +kernel
theorem rect_42_42 : (row 10).Rect 42 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 42
    (by decide) (by decide) (by decide) Cache084.coefficients Cache084.words
    Cache084.coefficients_checked Cache084.words_checked check_42_42
end Strichartz.Med.Finite31.Row10N084
