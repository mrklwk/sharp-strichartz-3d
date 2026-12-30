module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache141
import all Strichartz.Finite31AnalyticCache141
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N141
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_82_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 59 Cache141.coefficients Cache141.words=true := by decide +kernel
theorem rect_82_59 : (row 0).Rect 82 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 59
    (by decide) (by decide) (by decide) Cache141.coefficients Cache141.words
    Cache141.coefficients_checked Cache141.words_checked check_82_59
theorem check_81_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 60 Cache141.coefficients Cache141.words=true := by decide +kernel
theorem rect_81_60 : (row 0).Rect 81 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 60
    (by decide) (by decide) (by decide) Cache141.coefficients Cache141.words
    Cache141.coefficients_checked Cache141.words_checked check_81_60
theorem check_80_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 61 Cache141.coefficients Cache141.words=true := by decide +kernel
theorem rect_80_61 : (row 0).Rect 80 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 61
    (by decide) (by decide) (by decide) Cache141.coefficients Cache141.words
    Cache141.coefficients_checked Cache141.words_checked check_80_61
theorem check_79_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 62 Cache141.coefficients Cache141.words=true := by decide +kernel
theorem rect_79_62 : (row 0).Rect 79 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 62
    (by decide) (by decide) (by decide) Cache141.coefficients Cache141.words
    Cache141.coefficients_checked Cache141.words_checked check_79_62
theorem check_78_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 63 Cache141.coefficients Cache141.words=true := by decide +kernel
theorem rect_78_63 : (row 0).Rect 78 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 63
    (by decide) (by decide) (by decide) Cache141.coefficients Cache141.words
    Cache141.coefficients_checked Cache141.words_checked check_78_63
end Strichartz.Med.Finite31.Row00N141
