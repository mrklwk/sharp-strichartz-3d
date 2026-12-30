module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache081
import all Strichartz.Finite31AnalyticCache081
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N081
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_49_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 32 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_49_32 : (row 10).Rect 49 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 32
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_49_32
theorem check_48_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 33 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_48_33 : (row 10).Rect 48 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 33
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_48_33
theorem check_47_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 34 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_47_34 : (row 10).Rect 47 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 34
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_47_34
theorem check_46_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 35 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_46_35 : (row 10).Rect 46 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 35
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_46_35
theorem check_45_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 36 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_45_36 : (row 10).Rect 45 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 36
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_45_36
theorem check_44_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 37 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_44_37 : (row 10).Rect 44 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 37
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_44_37
theorem check_43_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 38 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_43_38 : (row 10).Rect 43 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 38
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_43_38
theorem check_42_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 39 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_42_39 : (row 10).Rect 42 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 39
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_42_39
theorem check_41_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 40 Cache081.coefficients Cache081.words=true := by decide +kernel
theorem rect_41_40 : (row 10).Rect 41 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 40
    (by decide) (by decide) (by decide) Cache081.coefficients Cache081.words
    Cache081.coefficients_checked Cache081.words_checked check_41_40
end Strichartz.Med.Finite31.Row10N081
