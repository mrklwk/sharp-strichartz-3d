module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache051
import all Strichartz.Finite31AnalyticCache051
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N051
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_32_19 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 32 19 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_32_19 : (row 10).Rect 32 19 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 32 19
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_32_19
theorem check_31_20 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 31 20 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_31_20 : (row 10).Rect 31 20 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 31 20
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_31_20
theorem check_30_21 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 30 21 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_30_21 : (row 10).Rect 30 21 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 30 21
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_30_21
theorem check_29_22 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 29 22 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_29_22 : (row 10).Rect 29 22 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 29 22
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_29_22
theorem check_28_23 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 28 23 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_28_23 : (row 10).Rect 28 23 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 28 23
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_28_23
theorem check_27_24 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 27 24 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_27_24 : (row 10).Rect 27 24 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 27 24
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_27_24
theorem check_26_25 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 26 25 Cache051.coefficients Cache051.words=true := by decide +kernel
theorem rect_26_25 : (row 10).Rect 26 25 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 26 25
    (by decide) (by decide) (by decide) Cache051.coefficients Cache051.words
    Cache051.coefficients_checked Cache051.words_checked check_26_25
end Strichartz.Med.Finite31.Row10N051
