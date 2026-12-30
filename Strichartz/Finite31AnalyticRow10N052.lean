module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache052
import all Strichartz.Finite31AnalyticCache052
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N052
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_33_19 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 33 19 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_33_19 : (row 10).Rect 33 19 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 33 19
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_33_19
theorem check_32_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 20 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_32_20 : (row 10).Rect 32 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 20
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_32_20
theorem check_31_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 21 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_31_21 : (row 10).Rect 31 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 21
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_31_21
theorem check_30_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 22 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_30_22 : (row 10).Rect 30 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 22
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_30_22
theorem check_29_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 23 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_29_23 : (row 10).Rect 29 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 23
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_29_23
theorem check_28_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 24 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_28_24 : (row 10).Rect 28 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 24
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_28_24
theorem check_27_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 25 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_27_25 : (row 10).Rect 27 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 25
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_27_25
theorem check_26_26 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 26 26 Cache052.coefficients Cache052.words=true := by decide +kernel
theorem rect_26_26 : (row 10).Rect 26 26 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 26 26
    (by decide) (by decide) (by decide) Cache052.coefficients Cache052.words
    Cache052.coefficients_checked Cache052.words_checked check_26_26
end Strichartz.Med.Finite31.Row10N052
