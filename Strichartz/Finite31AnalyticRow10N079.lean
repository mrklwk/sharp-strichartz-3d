module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache079
import all Strichartz.Finite31AnalyticCache079
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N079
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_48_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 31 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_48_31 : (row 10).Rect 48 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 31
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_48_31
theorem check_47_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 32 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_47_32 : (row 10).Rect 47 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 32
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_47_32
theorem check_46_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 33 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_46_33 : (row 10).Rect 46 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 33
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_46_33
theorem check_45_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 34 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_45_34 : (row 10).Rect 45 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 34
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_45_34
theorem check_44_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 35 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_44_35 : (row 10).Rect 44 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 35
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_44_35
theorem check_43_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 36 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_43_36 : (row 10).Rect 43 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 36
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_43_36
theorem check_42_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 37 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_42_37 : (row 10).Rect 42 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 37
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_42_37
theorem check_41_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 38 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_41_38 : (row 10).Rect 41 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 38
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_41_38
theorem check_40_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 39 Cache079.coefficients Cache079.words=true := by decide +kernel
theorem rect_40_39 : (row 10).Rect 40 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 39
    (by decide) (by decide) (by decide) Cache079.coefficients Cache079.words
    Cache079.coefficients_checked Cache079.words_checked check_40_39
end Strichartz.Med.Finite31.Row10N079
