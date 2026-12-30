module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache144
import all Strichartz.Finite31AnalyticCache144
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N144
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_83_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 61 Cache144.coefficients Cache144.words=true := by decide +kernel
theorem rect_83_61 : (row 0).Rect 83 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 61
    (by decide) (by decide) (by decide) Cache144.coefficients Cache144.words
    Cache144.coefficients_checked Cache144.words_checked check_83_61
theorem check_82_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 62 Cache144.coefficients Cache144.words=true := by decide +kernel
theorem rect_82_62 : (row 0).Rect 82 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 62
    (by decide) (by decide) (by decide) Cache144.coefficients Cache144.words
    Cache144.coefficients_checked Cache144.words_checked check_82_62
theorem check_81_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 63 Cache144.coefficients Cache144.words=true := by decide +kernel
theorem rect_81_63 : (row 0).Rect 81 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 63
    (by decide) (by decide) (by decide) Cache144.coefficients Cache144.words
    Cache144.coefficients_checked Cache144.words_checked check_81_63
theorem check_80_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 64 Cache144.coefficients Cache144.words=true := by decide +kernel
theorem rect_80_64 : (row 0).Rect 80 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 64
    (by decide) (by decide) (by decide) Cache144.coefficients Cache144.words
    Cache144.coefficients_checked Cache144.words_checked check_80_64
theorem check_79_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 65 Cache144.coefficients Cache144.words=true := by decide +kernel
theorem rect_79_65 : (row 0).Rect 79 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 65
    (by decide) (by decide) (by decide) Cache144.coefficients Cache144.words
    Cache144.coefficients_checked Cache144.words_checked check_79_65
end Strichartz.Med.Finite31.Row00N144
