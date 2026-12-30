module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache116
import all Strichartz.Finite31AnalyticCache116
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N116
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_68_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 48 Cache116.coefficients Cache116.words=true := by decide +kernel
theorem rect_68_48 : (row 0).Rect 68 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 48
    (by decide) (by decide) (by decide) Cache116.coefficients Cache116.words
    Cache116.coefficients_checked Cache116.words_checked check_68_48
theorem check_67_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 49 Cache116.coefficients Cache116.words=true := by decide +kernel
theorem rect_67_49 : (row 0).Rect 67 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 49
    (by decide) (by decide) (by decide) Cache116.coefficients Cache116.words
    Cache116.coefficients_checked Cache116.words_checked check_67_49
theorem check_66_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 50 Cache116.coefficients Cache116.words=true := by decide +kernel
theorem rect_66_50 : (row 0).Rect 66 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 50
    (by decide) (by decide) (by decide) Cache116.coefficients Cache116.words
    Cache116.coefficients_checked Cache116.words_checked check_66_50
end Strichartz.Med.Finite31.Row00N116
