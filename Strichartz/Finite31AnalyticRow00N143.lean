module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache143
import all Strichartz.Finite31AnalyticCache143
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N143
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_83_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 60 Cache143.coefficients Cache143.words=true := by decide +kernel
theorem rect_83_60 : (row 0).Rect 83 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 60
    (by decide) (by decide) (by decide) Cache143.coefficients Cache143.words
    Cache143.coefficients_checked Cache143.words_checked check_83_60
theorem check_82_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 61 Cache143.coefficients Cache143.words=true := by decide +kernel
theorem rect_82_61 : (row 0).Rect 82 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 61
    (by decide) (by decide) (by decide) Cache143.coefficients Cache143.words
    Cache143.coefficients_checked Cache143.words_checked check_82_61
theorem check_81_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 62 Cache143.coefficients Cache143.words=true := by decide +kernel
theorem rect_81_62 : (row 0).Rect 81 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 62
    (by decide) (by decide) (by decide) Cache143.coefficients Cache143.words
    Cache143.coefficients_checked Cache143.words_checked check_81_62
theorem check_80_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 63 Cache143.coefficients Cache143.words=true := by decide +kernel
theorem rect_80_63 : (row 0).Rect 80 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 63
    (by decide) (by decide) (by decide) Cache143.coefficients Cache143.words
    Cache143.coefficients_checked Cache143.words_checked check_80_63
theorem check_79_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 64 Cache143.coefficients Cache143.words=true := by decide +kernel
theorem rect_79_64 : (row 0).Rect 79 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 64
    (by decide) (by decide) (by decide) Cache143.coefficients Cache143.words
    Cache143.coefficients_checked Cache143.words_checked check_79_64
end Strichartz.Med.Finite31.Row00N143
