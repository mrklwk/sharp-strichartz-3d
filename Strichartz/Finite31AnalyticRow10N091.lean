module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache091
import all Strichartz.Finite31AnalyticCache091
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N091
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_55_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 55 36 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_55_36 : (row 10).Rect 55 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 55 36
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_55_36
theorem check_54_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 37 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_54_37 : (row 10).Rect 54 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 37
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_54_37
theorem check_53_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 38 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_53_38 : (row 10).Rect 53 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 38
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_53_38
theorem check_52_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 39 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_52_39 : (row 10).Rect 52 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 39
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_52_39
theorem check_51_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 40 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_51_40 : (row 10).Rect 51 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 40
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_51_40
theorem check_50_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 41 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_50_41 : (row 10).Rect 50 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 41
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_50_41
theorem check_49_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 42 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_49_42 : (row 10).Rect 49 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 42
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_49_42
theorem check_48_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 43 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_48_43 : (row 10).Rect 48 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 43
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_48_43
theorem check_47_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 44 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_47_44 : (row 10).Rect 47 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 44
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_47_44
theorem check_46_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 45 Cache091.coefficients Cache091.words=true := by decide +kernel
theorem rect_46_45 : (row 10).Rect 46 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 45
    (by decide) (by decide) (by decide) Cache091.coefficients Cache091.words
    Cache091.coefficients_checked Cache091.words_checked check_46_45
end Strichartz.Med.Finite31.Row10N091
