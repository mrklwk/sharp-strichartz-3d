module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache092
import all Strichartz.Finite31AnalyticCache092
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N092
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_55_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 55 37 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_55_37 : (row 10).Rect 55 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 55 37
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_55_37
theorem check_54_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 38 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_54_38 : (row 10).Rect 54 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 38
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_54_38
theorem check_53_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 39 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_53_39 : (row 10).Rect 53 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 39
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_53_39
theorem check_52_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 40 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_52_40 : (row 10).Rect 52 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 40
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_52_40
theorem check_51_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 41 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_51_41 : (row 10).Rect 51 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 41
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_51_41
theorem check_50_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 42 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_50_42 : (row 10).Rect 50 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 42
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_50_42
theorem check_49_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 43 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_49_43 : (row 10).Rect 49 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 43
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_49_43
theorem check_48_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 44 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_48_44 : (row 10).Rect 48 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 44
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_48_44
theorem check_47_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 45 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_47_45 : (row 10).Rect 47 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 45
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_47_45
theorem check_46_46 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 46 Cache092.coefficients Cache092.words=true := by decide +kernel
theorem rect_46_46 : (row 10).Rect 46 46 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 46
    (by decide) (by decide) (by decide) Cache092.coefficients Cache092.words
    Cache092.coefficients_checked Cache092.words_checked check_46_46
end Strichartz.Med.Finite31.Row10N092
