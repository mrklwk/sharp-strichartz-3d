module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache075
import all Strichartz.Finite31AnalyticCache075
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N075
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_46_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 29 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_46_29 : (row 10).Rect 46 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 29
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_46_29
theorem check_45_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 30 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_45_30 : (row 10).Rect 45 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 30
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_45_30
theorem check_44_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 31 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_44_31 : (row 10).Rect 44 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 31
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_44_31
theorem check_43_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 32 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_43_32 : (row 10).Rect 43 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 32
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_43_32
theorem check_42_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 33 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_42_33 : (row 10).Rect 42 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 33
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_42_33
theorem check_41_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 34 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_41_34 : (row 10).Rect 41 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 34
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_41_34
theorem check_40_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 35 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_40_35 : (row 10).Rect 40 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 35
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_40_35
theorem check_39_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 36 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_39_36 : (row 10).Rect 39 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 36
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_39_36
theorem check_38_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 37 Cache075.coefficients Cache075.words=true := by decide +kernel
theorem rect_38_37 : (row 10).Rect 38 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 37
    (by decide) (by decide) (by decide) Cache075.coefficients Cache075.words
    Cache075.coefficients_checked Cache075.words_checked check_38_37
end Strichartz.Med.Finite31.Row10N075
