module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache086
import all Strichartz.Finite31AnalyticCache086
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N086
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_52_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 34 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_52_34 : (row 10).Rect 52 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 34
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_52_34
theorem check_51_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 35 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_51_35 : (row 10).Rect 51 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 35
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_51_35
theorem check_50_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 36 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_50_36 : (row 10).Rect 50 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 36
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_50_36
theorem check_49_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 37 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_49_37 : (row 10).Rect 49 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 37
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_49_37
theorem check_48_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 38 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_48_38 : (row 10).Rect 48 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 38
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_48_38
theorem check_47_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 39 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_47_39 : (row 10).Rect 47 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 39
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_47_39
theorem check_46_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 40 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_46_40 : (row 10).Rect 46 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 40
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_46_40
theorem check_45_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 41 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_45_41 : (row 10).Rect 45 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 41
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_45_41
theorem check_44_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 42 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_44_42 : (row 10).Rect 44 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 42
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_44_42
theorem check_43_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 43 Cache086.coefficients Cache086.words=true := by decide +kernel
theorem rect_43_43 : (row 10).Rect 43 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 43
    (by decide) (by decide) (by decide) Cache086.coefficients Cache086.words
    Cache086.coefficients_checked Cache086.words_checked check_43_43
end Strichartz.Med.Finite31.Row10N086
