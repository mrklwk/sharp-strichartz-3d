module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache073
import all Strichartz.Finite31AnalyticCache073
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N073
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_45_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 28 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_45_28 : (row 10).Rect 45 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 28
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_45_28
theorem check_44_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 29 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_44_29 : (row 10).Rect 44 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 29
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_44_29
theorem check_43_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 30 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_43_30 : (row 10).Rect 43 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 30
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_43_30
theorem check_42_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 31 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_42_31 : (row 10).Rect 42 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 31
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_42_31
theorem check_41_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 32 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_41_32 : (row 10).Rect 41 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 32
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_41_32
theorem check_40_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 33 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_40_33 : (row 10).Rect 40 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 33
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_40_33
theorem check_39_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 34 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_39_34 : (row 10).Rect 39 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 34
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_39_34
theorem check_38_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 35 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_38_35 : (row 10).Rect 38 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 35
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_38_35
theorem check_37_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 36 Cache073.coefficients Cache073.words=true := by decide +kernel
theorem rect_37_36 : (row 10).Rect 37 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 36
    (by decide) (by decide) (by decide) Cache073.coefficients Cache073.words
    Cache073.coefficients_checked Cache073.words_checked check_37_36
end Strichartz.Med.Finite31.Row10N073
