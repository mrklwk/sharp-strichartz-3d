module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache076
import all Strichartz.Finite31AnalyticCache076
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N076
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_46_30 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 30 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_46_30 : (row 10).Rect 46 30 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 30
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_46_30
theorem check_45_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 31 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_45_31 : (row 10).Rect 45 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 31
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_45_31
theorem check_44_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 32 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_44_32 : (row 10).Rect 44 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 32
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_44_32
theorem check_43_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 33 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_43_33 : (row 10).Rect 43 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 33
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_43_33
theorem check_42_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 34 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_42_34 : (row 10).Rect 42 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 34
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_42_34
theorem check_41_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 35 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_41_35 : (row 10).Rect 41 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 35
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_41_35
theorem check_40_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 36 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_40_36 : (row 10).Rect 40 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 36
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_40_36
theorem check_39_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 37 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_39_37 : (row 10).Rect 39 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 37
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_39_37
theorem check_38_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 38 38 Cache076.coefficients Cache076.words=true := by decide +kernel
theorem rect_38_38 : (row 10).Rect 38 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 38 38
    (by decide) (by decide) (by decide) Cache076.coefficients Cache076.words
    Cache076.coefficients_checked Cache076.words_checked check_38_38
end Strichartz.Med.Finite31.Row10N076
