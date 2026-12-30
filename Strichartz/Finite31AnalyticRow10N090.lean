module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache090
import all Strichartz.Finite31AnalyticCache090
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N090
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_54_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 36 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_54_36 : (row 10).Rect 54 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 36
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_54_36
theorem check_53_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 37 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_53_37 : (row 10).Rect 53 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 37
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_53_37
theorem check_52_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 38 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_52_38 : (row 10).Rect 52 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 38
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_52_38
theorem check_51_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 39 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_51_39 : (row 10).Rect 51 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 39
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_51_39
theorem check_50_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 40 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_50_40 : (row 10).Rect 50 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 40
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_50_40
theorem check_49_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 41 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_49_41 : (row 10).Rect 49 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 41
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_49_41
theorem check_48_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 42 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_48_42 : (row 10).Rect 48 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 42
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_48_42
theorem check_47_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 43 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_47_43 : (row 10).Rect 47 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 43
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_47_43
theorem check_46_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 44 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_46_44 : (row 10).Rect 46 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 44
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_46_44
theorem check_45_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 45 Cache090.coefficients Cache090.words=true := by decide +kernel
theorem rect_45_45 : (row 10).Rect 45 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 45
    (by decide) (by decide) (by decide) Cache090.coefficients Cache090.words
    Cache090.coefficients_checked Cache090.words_checked check_45_45
end Strichartz.Med.Finite31.Row10N090
