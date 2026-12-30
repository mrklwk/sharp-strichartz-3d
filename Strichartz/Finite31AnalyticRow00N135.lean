module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache135
import all Strichartz.Finite31AnalyticCache135
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N135
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_79_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 56 Cache135.coefficients Cache135.words=true := by decide +kernel
theorem rect_79_56 : (row 0).Rect 79 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 56
    (by decide) (by decide) (by decide) Cache135.coefficients Cache135.words
    Cache135.coefficients_checked Cache135.words_checked check_79_56
theorem check_78_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 57 Cache135.coefficients Cache135.words=true := by decide +kernel
theorem rect_78_57 : (row 0).Rect 78 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 57
    (by decide) (by decide) (by decide) Cache135.coefficients Cache135.words
    Cache135.coefficients_checked Cache135.words_checked check_78_57
theorem check_77_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 58 Cache135.coefficients Cache135.words=true := by decide +kernel
theorem rect_77_58 : (row 0).Rect 77 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 58
    (by decide) (by decide) (by decide) Cache135.coefficients Cache135.words
    Cache135.coefficients_checked Cache135.words_checked check_77_58
theorem check_76_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 59 Cache135.coefficients Cache135.words=true := by decide +kernel
theorem rect_76_59 : (row 0).Rect 76 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 59
    (by decide) (by decide) (by decide) Cache135.coefficients Cache135.words
    Cache135.coefficients_checked Cache135.words_checked check_76_59
theorem check_75_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 60 Cache135.coefficients Cache135.words=true := by decide +kernel
theorem rect_75_60 : (row 0).Rect 75 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 60
    (by decide) (by decide) (by decide) Cache135.coefficients Cache135.words
    Cache135.coefficients_checked Cache135.words_checked check_75_60
end Strichartz.Med.Finite31.Row00N135
