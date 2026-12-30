module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache137
import all Strichartz.Finite31AnalyticCache137
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N137
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_80_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 57 Cache137.coefficients Cache137.words=true := by decide +kernel
theorem rect_80_57 : (row 0).Rect 80 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 57
    (by decide) (by decide) (by decide) Cache137.coefficients Cache137.words
    Cache137.coefficients_checked Cache137.words_checked check_80_57
theorem check_79_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 58 Cache137.coefficients Cache137.words=true := by decide +kernel
theorem rect_79_58 : (row 0).Rect 79 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 58
    (by decide) (by decide) (by decide) Cache137.coefficients Cache137.words
    Cache137.coefficients_checked Cache137.words_checked check_79_58
theorem check_78_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 59 Cache137.coefficients Cache137.words=true := by decide +kernel
theorem rect_78_59 : (row 0).Rect 78 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 59
    (by decide) (by decide) (by decide) Cache137.coefficients Cache137.words
    Cache137.coefficients_checked Cache137.words_checked check_78_59
theorem check_77_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 60 Cache137.coefficients Cache137.words=true := by decide +kernel
theorem rect_77_60 : (row 0).Rect 77 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 60
    (by decide) (by decide) (by decide) Cache137.coefficients Cache137.words
    Cache137.coefficients_checked Cache137.words_checked check_77_60
theorem check_76_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 61 Cache137.coefficients Cache137.words=true := by decide +kernel
theorem rect_76_61 : (row 0).Rect 76 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 61
    (by decide) (by decide) (by decide) Cache137.coefficients Cache137.words
    Cache137.coefficients_checked Cache137.words_checked check_76_61
end Strichartz.Med.Finite31.Row00N137
