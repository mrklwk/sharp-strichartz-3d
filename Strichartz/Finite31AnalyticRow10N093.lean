module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache093
import all Strichartz.Finite31AnalyticCache093
public import Strichartz.Finite30DegreeRow10
import all Strichartz.Finite30DegreeRow10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row10N093
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_56_37 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 56 37 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_56_37 : (row 10).Rect 56 37 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 56 37
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_56_37
theorem check_55_38 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 55 38 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_55_38 : (row 10).Rect 55 38 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 55 38
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_55_38
theorem check_54_39 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 54 39 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_54_39 : (row 10).Rect 54 39 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 54 39
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_54_39
theorem check_53_40 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 53 40 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_53_40 : (row 10).Rect 53 40 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 53 40
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_53_40
theorem check_52_41 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 52 41 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_52_41 : (row 10).Rect 52 41 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 52 41
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_52_41
theorem check_51_42 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 51 42 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_51_42 : (row 10).Rect 51 42 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 51 42
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_51_42
theorem check_50_43 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 50 43 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_50_43 : (row 10).Rect 50 43 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 50 43
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_50_43
theorem check_49_44 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 49 44 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_49_44 : (row 10).Rect 49 44 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 49 44
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_49_44
theorem check_48_45 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 48 45 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_48_45 : (row 10).Rect 48 45 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 48 45
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_48_45
theorem check_47_46 : cachedDegreeCheck (row 10) DegreeRow10.L DegreeRow10.H 47 46 Cache093.coefficients Cache093.words=true := by decide +kernel
theorem rect_47_46 : (row 10).Rect 47 46 :=
  rect_of_cachedDegree (row 10) (checked 10 (by decide))
    DegreeRow10.L DegreeRow10.H DegreeRow10.lowers 47 46
    (by decide) (by decide) (by decide) Cache093.coefficients Cache093.words
    Cache093.coefficients_checked Cache093.words_checked check_47_46
end Strichartz.Med.Finite31.Row10N093
