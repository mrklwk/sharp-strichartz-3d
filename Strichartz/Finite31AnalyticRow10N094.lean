module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache094
import all Strichartz.Finite31AnalyticCache094
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N094
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_56_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 56 38 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_56_38 : (row 10).Rect 56 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 56 38
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_56_38
theorem check_55_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 55 39 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_55_39 : (row 10).Rect 55 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 55 39
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_55_39
theorem check_54_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 40 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_54_40 : (row 10).Rect 54 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 40
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_54_40
theorem check_53_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 41 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_53_41 : (row 10).Rect 53 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 41
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_53_41
theorem check_52_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 42 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_52_42 : (row 10).Rect 52 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 42
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_52_42
theorem check_51_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 43 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_51_43 : (row 10).Rect 51 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 43
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_51_43
theorem check_50_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 44 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_50_44 : (row 10).Rect 50 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 44
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_50_44
theorem check_49_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 45 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_49_45 : (row 10).Rect 49 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 45
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_49_45
theorem check_48_46 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 46 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_48_46 : (row 10).Rect 48 46 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 46
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_48_46
theorem check_47_47 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 47 Cache094.coefficients Cache094.words=true := by decide +kernel
theorem rect_47_47 : (row 10).Rect 47 47 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 47
    (by decide) (by decide) (by decide) Cache094.coefficients Cache094.words
    Cache094.coefficients_checked Cache094.words_checked check_47_47
end Strichartz.Med.Finite31.Row10N094
