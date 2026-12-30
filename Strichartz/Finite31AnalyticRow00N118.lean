module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache118
import all Strichartz.Finite31AnalyticCache118
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N118
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_69_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 49 Cache118.coefficients Cache118.words=true := by decide +kernel
theorem rect_69_49 : (row 0).Rect 69 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 49
    (by decide) (by decide) (by decide) Cache118.coefficients Cache118.words
    Cache118.coefficients_checked Cache118.words_checked check_69_49
theorem check_68_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 50 Cache118.coefficients Cache118.words=true := by decide +kernel
theorem rect_68_50 : (row 0).Rect 68 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 50
    (by decide) (by decide) (by decide) Cache118.coefficients Cache118.words
    Cache118.coefficients_checked Cache118.words_checked check_68_50
theorem check_67_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 51 Cache118.coefficients Cache118.words=true := by decide +kernel
theorem rect_67_51 : (row 0).Rect 67 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 51
    (by decide) (by decide) (by decide) Cache118.coefficients Cache118.words
    Cache118.coefficients_checked Cache118.words_checked check_67_51
end Strichartz.Med.Finite31.Row00N118
