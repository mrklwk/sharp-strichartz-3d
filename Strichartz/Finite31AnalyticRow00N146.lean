module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache146
import all Strichartz.Finite31AnalyticCache146
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N146
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_85_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 61 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_85_61 : (row 0).Rect 85 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 61
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_85_61
theorem check_84_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 62 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_84_62 : (row 0).Rect 84 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 62
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_84_62
theorem check_83_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 63 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_83_63 : (row 0).Rect 83 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 63
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_83_63
theorem check_82_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 64 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_82_64 : (row 0).Rect 82 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 64
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_82_64
theorem check_81_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 65 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_81_65 : (row 0).Rect 81 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 65
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_81_65
theorem check_80_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 66 Cache146.coefficients Cache146.words=true := by decide +kernel
theorem rect_80_66 : (row 0).Rect 80 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 66
    (by decide) (by decide) (by decide) Cache146.coefficients Cache146.words
    Cache146.coefficients_checked Cache146.words_checked check_80_66
end Strichartz.Med.Finite31.Row00N146
