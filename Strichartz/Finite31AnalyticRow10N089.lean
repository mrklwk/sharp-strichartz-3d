module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache089
import all Strichartz.Finite31AnalyticCache089
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N089
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_53_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 36 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_53_36 : (row 10).Rect 53 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 36
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_53_36
theorem check_52_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 37 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_52_37 : (row 10).Rect 52 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 37
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_52_37
theorem check_51_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 38 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_51_38 : (row 10).Rect 51 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 38
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_51_38
theorem check_50_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 39 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_50_39 : (row 10).Rect 50 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 39
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_50_39
theorem check_49_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 40 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_49_40 : (row 10).Rect 49 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 40
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_49_40
theorem check_48_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 41 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_48_41 : (row 10).Rect 48 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 41
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_48_41
theorem check_47_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 42 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_47_42 : (row 10).Rect 47 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 42
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_47_42
theorem check_46_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 43 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_46_43 : (row 10).Rect 46 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 43
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_46_43
theorem check_45_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 44 Cache089.coefficients Cache089.words=true := by decide +kernel
theorem rect_45_44 : (row 10).Rect 45 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 44
    (by decide) (by decide) (by decide) Cache089.coefficients Cache089.words
    Cache089.coefficients_checked Cache089.words_checked check_45_44
end Strichartz.Med.Finite31.Row10N089
