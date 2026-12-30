module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache129
import all Strichartz.Finite31AnalyticCache129
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N129
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_75_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 54 Cache129.coefficients Cache129.words=true := by decide +kernel
theorem rect_75_54 : (row 0).Rect 75 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 54
    (by decide) (by decide) (by decide) Cache129.coefficients Cache129.words
    Cache129.coefficients_checked Cache129.words_checked check_75_54
theorem check_74_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 55 Cache129.coefficients Cache129.words=true := by decide +kernel
theorem rect_74_55 : (row 0).Rect 74 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 55
    (by decide) (by decide) (by decide) Cache129.coefficients Cache129.words
    Cache129.coefficients_checked Cache129.words_checked check_74_55
theorem check_73_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 56 Cache129.coefficients Cache129.words=true := by decide +kernel
theorem rect_73_56 : (row 0).Rect 73 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 56
    (by decide) (by decide) (by decide) Cache129.coefficients Cache129.words
    Cache129.coefficients_checked Cache129.words_checked check_73_56
theorem check_72_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 57 Cache129.coefficients Cache129.words=true := by decide +kernel
theorem rect_72_57 : (row 0).Rect 72 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 57
    (by decide) (by decide) (by decide) Cache129.coefficients Cache129.words
    Cache129.coefficients_checked Cache129.words_checked check_72_57
end Strichartz.Med.Finite31.Row00N129
