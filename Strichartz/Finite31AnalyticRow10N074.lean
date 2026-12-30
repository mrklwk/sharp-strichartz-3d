module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache074
import all Strichartz.Finite31AnalyticCache074
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N074
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_45_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 29 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_45_29 : (row 10).Rect 45 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 29
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_45_29
theorem check_44_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 30 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_44_30 : (row 10).Rect 44 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 30
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_44_30
theorem check_43_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 31 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_43_31 : (row 10).Rect 43 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 31
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_43_31
theorem check_42_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 32 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_42_32 : (row 10).Rect 42 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 32
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_42_32
theorem check_41_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 33 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_41_33 : (row 10).Rect 41 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 33
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_41_33
theorem check_40_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 34 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_40_34 : (row 10).Rect 40 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 34
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_40_34
theorem check_39_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 35 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_39_35 : (row 10).Rect 39 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 35
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_39_35
theorem check_38_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 36 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_38_36 : (row 10).Rect 38 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 36
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_38_36
theorem check_37_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 37 Cache074.coefficients Cache074.words=true := by decide +kernel
theorem rect_37_37 : (row 10).Rect 37 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 37
    (by decide) (by decide) (by decide) Cache074.coefficients Cache074.words
    Cache074.coefficients_checked Cache074.words_checked check_37_37
end Strichartz.Med.Finite31.Row10N074
