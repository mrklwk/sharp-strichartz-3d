module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache078
import all Strichartz.Finite31AnalyticCache078
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N078
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_47_31 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 31 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_47_31 : (row 10).Rect 47 31 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 31
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_47_31
theorem check_46_32 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 46 32 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_46_32 : (row 10).Rect 46 32 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 46 32
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_46_32
theorem check_45_33 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 45 33 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_45_33 : (row 10).Rect 45 33 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 45 33
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_45_33
theorem check_44_34 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 44 34 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_44_34 : (row 10).Rect 44 34 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 44 34
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_44_34
theorem check_43_35 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 43 35 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_43_35 : (row 10).Rect 43 35 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 43 35
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_43_35
theorem check_42_36 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 42 36 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_42_36 : (row 10).Rect 42 36 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 42 36
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_42_36
theorem check_41_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 41 37 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_41_37 : (row 10).Rect 41 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 41 37
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_41_37
theorem check_40_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 40 38 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_40_38 : (row 10).Rect 40 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 40 38
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_40_38
theorem check_39_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 39 39 Cache078.coefficients Cache078.words=true := by decide +kernel
theorem rect_39_39 : (row 10).Rect 39 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 39 39
    (by decide) (by decide) (by decide) Cache078.coefficients Cache078.words
    Cache078.coefficients_checked Cache078.words_checked check_39_39
end Strichartz.Med.Finite31.Row10N078
