module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache095
import all Strichartz.Finite31AnalyticCache095
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N095
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_57_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 57 38 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_57_38 : (row 10).Rect 57 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 57 38
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_57_38
theorem check_56_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 56 39 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_56_39 : (row 10).Rect 56 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 56 39
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_56_39
theorem check_55_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 55 40 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_55_40 : (row 10).Rect 55 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 55 40
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_55_40
theorem check_54_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 41 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_54_41 : (row 10).Rect 54 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 41
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_54_41
theorem check_53_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 42 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_53_42 : (row 10).Rect 53 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 42
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_53_42
theorem check_52_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 43 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_52_43 : (row 10).Rect 52 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 43
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_52_43
theorem check_51_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 44 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_51_44 : (row 10).Rect 51 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 44
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_51_44
theorem check_50_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 45 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_50_45 : (row 10).Rect 50 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 45
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_50_45
theorem check_49_46 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 46 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_49_46 : (row 10).Rect 49 46 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 46
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_49_46
theorem check_48_47 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 47 Cache095.coefficients Cache095.words=true := by decide +kernel
theorem rect_48_47 : (row 10).Rect 48 47 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 47
    (by decide) (by decide) (by decide) Cache095.coefficients Cache095.words
    Cache095.coefficients_checked Cache095.words_checked check_48_47
end Strichartz.Med.Finite31.Row10N095
