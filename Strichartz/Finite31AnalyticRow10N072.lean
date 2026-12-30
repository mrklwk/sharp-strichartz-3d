module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache072
import all Strichartz.Finite31AnalyticCache072
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N072
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_44_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 28 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_44_28 : (row 10).Rect 44 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 28
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_44_28
theorem check_43_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 29 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_43_29 : (row 10).Rect 43 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 29
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_43_29
theorem check_42_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 30 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_42_30 : (row 10).Rect 42 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 30
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_42_30
theorem check_41_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 31 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_41_31 : (row 10).Rect 41 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 31
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_41_31
theorem check_40_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 32 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_40_32 : (row 10).Rect 40 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 32
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_40_32
theorem check_39_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 33 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_39_33 : (row 10).Rect 39 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 33
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_39_33
theorem check_38_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 34 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_38_34 : (row 10).Rect 38 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 34
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_38_34
theorem check_37_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 37 35 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_37_35 : (row 10).Rect 37 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 37 35
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_37_35
theorem check_36_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 36 Cache072.coefficients Cache072.words=true := by decide +kernel
theorem rect_36_36 : (row 10).Rect 36 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 36
    (by decide) (by decide) (by decide) Cache072.coefficients Cache072.words
    Cache072.coefficients_checked Cache072.words_checked check_36_36
end Strichartz.Med.Finite31.Row10N072
