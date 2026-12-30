module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache136
import all Strichartz.Finite31AnalyticCache136
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N136
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_79_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 57 Cache136.coefficients Cache136.words=true := by decide +kernel
theorem rect_79_57 : (row 0).Rect 79 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 57
    (by decide) (by decide) (by decide) Cache136.coefficients Cache136.words
    Cache136.coefficients_checked Cache136.words_checked check_79_57
theorem check_78_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 58 Cache136.coefficients Cache136.words=true := by decide +kernel
theorem rect_78_58 : (row 0).Rect 78 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 58
    (by decide) (by decide) (by decide) Cache136.coefficients Cache136.words
    Cache136.coefficients_checked Cache136.words_checked check_78_58
theorem check_77_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 59 Cache136.coefficients Cache136.words=true := by decide +kernel
theorem rect_77_59 : (row 0).Rect 77 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 59
    (by decide) (by decide) (by decide) Cache136.coefficients Cache136.words
    Cache136.coefficients_checked Cache136.words_checked check_77_59
theorem check_76_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 60 Cache136.coefficients Cache136.words=true := by decide +kernel
theorem rect_76_60 : (row 0).Rect 76 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 60
    (by decide) (by decide) (by decide) Cache136.coefficients Cache136.words
    Cache136.coefficients_checked Cache136.words_checked check_76_60
theorem check_75_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 61 Cache136.coefficients Cache136.words=true := by decide +kernel
theorem rect_75_61 : (row 0).Rect 75 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 61
    (by decide) (by decide) (by decide) Cache136.coefficients Cache136.words
    Cache136.coefficients_checked Cache136.words_checked check_75_61
end Strichartz.Med.Finite31.Row00N136
