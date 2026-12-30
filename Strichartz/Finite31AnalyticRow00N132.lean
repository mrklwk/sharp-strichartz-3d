module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache132
import all Strichartz.Finite31AnalyticCache132
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N132
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_77_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 55 Cache132.coefficients Cache132.words=true := by decide +kernel
theorem rect_77_55 : (row 0).Rect 77 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 55
    (by decide) (by decide) (by decide) Cache132.coefficients Cache132.words
    Cache132.coefficients_checked Cache132.words_checked check_77_55
theorem check_76_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 56 Cache132.coefficients Cache132.words=true := by decide +kernel
theorem rect_76_56 : (row 0).Rect 76 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 56
    (by decide) (by decide) (by decide) Cache132.coefficients Cache132.words
    Cache132.coefficients_checked Cache132.words_checked check_76_56
theorem check_75_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 57 Cache132.coefficients Cache132.words=true := by decide +kernel
theorem rect_75_57 : (row 0).Rect 75 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 57
    (by decide) (by decide) (by decide) Cache132.coefficients Cache132.words
    Cache132.coefficients_checked Cache132.words_checked check_75_57
theorem check_74_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 58 Cache132.coefficients Cache132.words=true := by decide +kernel
theorem rect_74_58 : (row 0).Rect 74 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 58
    (by decide) (by decide) (by decide) Cache132.coefficients Cache132.words
    Cache132.coefficients_checked Cache132.words_checked check_74_58
theorem check_73_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 59 Cache132.coefficients Cache132.words=true := by decide +kernel
theorem rect_73_59 : (row 0).Rect 73 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 59
    (by decide) (by decide) (by decide) Cache132.coefficients Cache132.words
    Cache132.coefficients_checked Cache132.words_checked check_73_59
end Strichartz.Med.Finite31.Row00N132
