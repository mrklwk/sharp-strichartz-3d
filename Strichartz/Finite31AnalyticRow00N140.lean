module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache140
import all Strichartz.Finite31AnalyticCache140
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N140
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_81_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 59 Cache140.coefficients Cache140.words=true := by decide +kernel
theorem rect_81_59 : (row 0).Rect 81 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 59
    (by decide) (by decide) (by decide) Cache140.coefficients Cache140.words
    Cache140.coefficients_checked Cache140.words_checked check_81_59
theorem check_80_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 60 Cache140.coefficients Cache140.words=true := by decide +kernel
theorem rect_80_60 : (row 0).Rect 80 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 60
    (by decide) (by decide) (by decide) Cache140.coefficients Cache140.words
    Cache140.coefficients_checked Cache140.words_checked check_80_60
theorem check_79_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 61 Cache140.coefficients Cache140.words=true := by decide +kernel
theorem rect_79_61 : (row 0).Rect 79 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 61
    (by decide) (by decide) (by decide) Cache140.coefficients Cache140.words
    Cache140.coefficients_checked Cache140.words_checked check_79_61
theorem check_78_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 62 Cache140.coefficients Cache140.words=true := by decide +kernel
theorem rect_78_62 : (row 0).Rect 78 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 62
    (by decide) (by decide) (by decide) Cache140.coefficients Cache140.words
    Cache140.coefficients_checked Cache140.words_checked check_78_62
theorem check_77_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 63 Cache140.coefficients Cache140.words=true := by decide +kernel
theorem rect_77_63 : (row 0).Rect 77 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 63
    (by decide) (by decide) (by decide) Cache140.coefficients Cache140.words
    Cache140.coefficients_checked Cache140.words_checked check_77_63
end Strichartz.Med.Finite31.Row00N140
