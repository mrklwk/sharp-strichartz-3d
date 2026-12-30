module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache121
import all Strichartz.Finite31AnalyticCache121
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N121
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_71_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 50 Cache121.coefficients Cache121.words=true := by decide +kernel
theorem rect_71_50 : (row 0).Rect 71 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 50
    (by decide) (by decide) (by decide) Cache121.coefficients Cache121.words
    Cache121.coefficients_checked Cache121.words_checked check_71_50
theorem check_70_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 51 Cache121.coefficients Cache121.words=true := by decide +kernel
theorem rect_70_51 : (row 0).Rect 70 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 51
    (by decide) (by decide) (by decide) Cache121.coefficients Cache121.words
    Cache121.coefficients_checked Cache121.words_checked check_70_51
theorem check_69_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 52 Cache121.coefficients Cache121.words=true := by decide +kernel
theorem rect_69_52 : (row 0).Rect 69 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 52
    (by decide) (by decide) (by decide) Cache121.coefficients Cache121.words
    Cache121.coefficients_checked Cache121.words_checked check_69_52
theorem check_68_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 53 Cache121.coefficients Cache121.words=true := by decide +kernel
theorem rect_68_53 : (row 0).Rect 68 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 53
    (by decide) (by decide) (by decide) Cache121.coefficients Cache121.words
    Cache121.coefficients_checked Cache121.words_checked check_68_53
end Strichartz.Med.Finite31.Row00N121
