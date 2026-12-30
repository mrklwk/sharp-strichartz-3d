module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache117
import all Strichartz.Finite31AnalyticCache117
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N117
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_69_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 48 Cache117.coefficients Cache117.words=true := by decide +kernel
theorem rect_69_48 : (row 0).Rect 69 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 48
    (by decide) (by decide) (by decide) Cache117.coefficients Cache117.words
    Cache117.coefficients_checked Cache117.words_checked check_69_48
theorem check_68_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 49 Cache117.coefficients Cache117.words=true := by decide +kernel
theorem rect_68_49 : (row 0).Rect 68 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 49
    (by decide) (by decide) (by decide) Cache117.coefficients Cache117.words
    Cache117.coefficients_checked Cache117.words_checked check_68_49
theorem check_67_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 50 Cache117.coefficients Cache117.words=true := by decide +kernel
theorem rect_67_50 : (row 0).Rect 67 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 50
    (by decide) (by decide) (by decide) Cache117.coefficients Cache117.words
    Cache117.coefficients_checked Cache117.words_checked check_67_50
theorem check_66_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 51 Cache117.coefficients Cache117.words=true := by decide +kernel
theorem rect_66_51 : (row 0).Rect 66 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 51
    (by decide) (by decide) (by decide) Cache117.coefficients Cache117.words
    Cache117.coefficients_checked Cache117.words_checked check_66_51
end Strichartz.Med.Finite31.Row00N117
