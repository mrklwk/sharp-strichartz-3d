module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache058
import all Strichartz.Finite31AnalyticCache058
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N058
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_36_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 36 22 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_36_22 : (row 10).Rect 36 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 36 22
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_36_22
theorem check_35_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 35 23 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_35_23 : (row 10).Rect 35 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 35 23
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_35_23
theorem check_34_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 34 24 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_34_24 : (row 10).Rect 34 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 34 24
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_34_24
theorem check_33_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 25 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_33_25 : (row 10).Rect 33 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 25
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_33_25
theorem check_32_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 26 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_32_26 : (row 10).Rect 32 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 26
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_32_26
theorem check_31_27 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 27 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_31_27 : (row 10).Rect 31 27 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 27
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_31_27
theorem check_30_28 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 28 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_30_28 : (row 10).Rect 30 28 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 28
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_30_28
theorem check_29_29 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 29 Cache058.coefficients Cache058.words=true := by decide +kernel
theorem rect_29_29 : (row 10).Rect 29 29 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 29
    (by decide) (by decide) (by decide) Cache058.coefficients Cache058.words
    Cache058.coefficients_checked Cache058.words_checked check_29_29
end Strichartz.Med.Finite31.Row10N058
