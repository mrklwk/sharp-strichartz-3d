module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache088
import all Strichartz.Finite31AnalyticCache088
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N088
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_53_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 35 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_53_35 : (row 10).Rect 53 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 35
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_53_35
theorem check_52_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 36 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_52_36 : (row 10).Rect 52 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 36
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_52_36
theorem check_51_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 37 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_51_37 : (row 10).Rect 51 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 37
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_51_37
theorem check_50_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 38 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_50_38 : (row 10).Rect 50 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 38
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_50_38
theorem check_49_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 39 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_49_39 : (row 10).Rect 49 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 39
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_49_39
theorem check_48_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 40 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_48_40 : (row 10).Rect 48 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 40
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_48_40
theorem check_47_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 41 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_47_41 : (row 10).Rect 47 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 41
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_47_41
theorem check_46_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 42 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_46_42 : (row 10).Rect 46 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 42
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_46_42
theorem check_45_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 43 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_45_43 : (row 10).Rect 45 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 43
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_45_43
theorem check_44_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 44 Cache088.coefficients Cache088.words=true := by decide +kernel
theorem rect_44_44 : (row 10).Rect 44 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 44
    (by decide) (by decide) (by decide) Cache088.coefficients Cache088.words
    Cache088.coefficients_checked Cache088.words_checked check_44_44
end Strichartz.Med.Finite31.Row10N088
