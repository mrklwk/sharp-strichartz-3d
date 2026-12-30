module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache067
import all Strichartz.Finite31AnalyticCache067
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N067
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_41_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 26 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_41_26 : (row 10).Rect 41 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 26
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_41_26
theorem check_40_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 27 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_40_27 : (row 10).Rect 40 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 27
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_40_27
theorem check_39_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 28 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_39_28 : (row 10).Rect 39 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 28
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_39_28
theorem check_38_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 29 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_38_29 : (row 10).Rect 38 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 29
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_38_29
theorem check_37_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 30 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_37_30 : (row 10).Rect 37 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 30
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_37_30
theorem check_36_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 31 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_36_31 : (row 10).Rect 36 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 31
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_36_31
theorem check_35_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 32 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_35_32 : (row 10).Rect 35 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 32
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_35_32
theorem check_34_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 33 Cache067.coefficients Cache067.words=true := by decide +kernel
theorem rect_34_33 : (row 10).Rect 34 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 33
    (by decide) (by decide) (by decide) Cache067.coefficients Cache067.words
    Cache067.coefficients_checked Cache067.words_checked check_34_33
end Strichartz.Med.Finite31.Row10N067
