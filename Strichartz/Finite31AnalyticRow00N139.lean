module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache139
import all Strichartz.Finite31AnalyticCache139
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N139
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_81_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 58 Cache139.coefficients Cache139.words=true := by decide +kernel
theorem rect_81_58 : (row 0).Rect 81 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 58
    (by decide) (by decide) (by decide) Cache139.coefficients Cache139.words
    Cache139.coefficients_checked Cache139.words_checked check_81_58
theorem check_80_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 59 Cache139.coefficients Cache139.words=true := by decide +kernel
theorem rect_80_59 : (row 0).Rect 80 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 59
    (by decide) (by decide) (by decide) Cache139.coefficients Cache139.words
    Cache139.coefficients_checked Cache139.words_checked check_80_59
theorem check_79_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 60 Cache139.coefficients Cache139.words=true := by decide +kernel
theorem rect_79_60 : (row 0).Rect 79 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 60
    (by decide) (by decide) (by decide) Cache139.coefficients Cache139.words
    Cache139.coefficients_checked Cache139.words_checked check_79_60
theorem check_78_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 61 Cache139.coefficients Cache139.words=true := by decide +kernel
theorem rect_78_61 : (row 0).Rect 78 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 61
    (by decide) (by decide) (by decide) Cache139.coefficients Cache139.words
    Cache139.coefficients_checked Cache139.words_checked check_78_61
theorem check_77_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 62 Cache139.coefficients Cache139.words=true := by decide +kernel
theorem rect_77_62 : (row 0).Rect 77 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 62
    (by decide) (by decide) (by decide) Cache139.coefficients Cache139.words
    Cache139.coefficients_checked Cache139.words_checked check_77_62
end Strichartz.Med.Finite31.Row00N139
