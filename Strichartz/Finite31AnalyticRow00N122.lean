module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache122
import all Strichartz.Finite31AnalyticCache122
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N122
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_72_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 50 Cache122.coefficients Cache122.words=true := by decide +kernel
theorem rect_72_50 : (row 0).Rect 72 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 50
    (by decide) (by decide) (by decide) Cache122.coefficients Cache122.words
    Cache122.coefficients_checked Cache122.words_checked check_72_50
theorem check_71_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 51 Cache122.coefficients Cache122.words=true := by decide +kernel
theorem rect_71_51 : (row 0).Rect 71 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 51
    (by decide) (by decide) (by decide) Cache122.coefficients Cache122.words
    Cache122.coefficients_checked Cache122.words_checked check_71_51
theorem check_70_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 52 Cache122.coefficients Cache122.words=true := by decide +kernel
theorem rect_70_52 : (row 0).Rect 70 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 52
    (by decide) (by decide) (by decide) Cache122.coefficients Cache122.words
    Cache122.coefficients_checked Cache122.words_checked check_70_52
theorem check_69_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 53 Cache122.coefficients Cache122.words=true := by decide +kernel
theorem rect_69_53 : (row 0).Rect 69 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 53
    (by decide) (by decide) (by decide) Cache122.coefficients Cache122.words
    Cache122.coefficients_checked Cache122.words_checked check_69_53
end Strichartz.Med.Finite31.Row00N122
