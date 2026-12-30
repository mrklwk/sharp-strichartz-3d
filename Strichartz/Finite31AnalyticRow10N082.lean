module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache082
import all Strichartz.Finite31AnalyticCache082
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N082
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_50_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 32 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_50_32 : (row 10).Rect 50 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 32
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_50_32
theorem check_49_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 33 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_49_33 : (row 10).Rect 49 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 33
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_49_33
theorem check_48_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 34 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_48_34 : (row 10).Rect 48 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 34
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_48_34
theorem check_47_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 35 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_47_35 : (row 10).Rect 47 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 35
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_47_35
theorem check_46_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 36 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_46_36 : (row 10).Rect 46 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 36
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_46_36
theorem check_45_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 37 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_45_37 : (row 10).Rect 45 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 37
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_45_37
theorem check_44_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 38 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_44_38 : (row 10).Rect 44 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 38
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_44_38
theorem check_43_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 39 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_43_39 : (row 10).Rect 43 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 39
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_43_39
theorem check_42_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 40 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_42_40 : (row 10).Rect 42 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 40
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_42_40
theorem check_41_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 41 Cache082.coefficients Cache082.words=true := by decide +kernel
theorem rect_41_41 : (row 10).Rect 41 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 41
    (by decide) (by decide) (by decide) Cache082.coefficients Cache082.words
    Cache082.coefficients_checked Cache082.words_checked check_41_41
end Strichartz.Med.Finite31.Row10N082
