module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache080
import all Strichartz.Finite31AnalyticCache080
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N080
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_48_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 32 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_48_32 : (row 10).Rect 48 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 32
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_48_32
theorem check_47_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 33 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_47_33 : (row 10).Rect 47 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 33
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_47_33
theorem check_46_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 34 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_46_34 : (row 10).Rect 46 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 34
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_46_34
theorem check_45_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 35 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_45_35 : (row 10).Rect 45 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 35
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_45_35
theorem check_44_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 36 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_44_36 : (row 10).Rect 44 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 36
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_44_36
theorem check_43_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 37 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_43_37 : (row 10).Rect 43 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 37
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_43_37
theorem check_42_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 38 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_42_38 : (row 10).Rect 42 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 38
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_42_38
theorem check_41_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 39 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_41_39 : (row 10).Rect 41 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 39
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_41_39
theorem check_40_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 40 Cache080.coefficients Cache080.words=true := by decide +kernel
theorem rect_40_40 : (row 10).Rect 40 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 40
    (by decide) (by decide) (by decide) Cache080.coefficients Cache080.words
    Cache080.coefficients_checked Cache080.words_checked check_40_40
end Strichartz.Med.Finite31.Row10N080
