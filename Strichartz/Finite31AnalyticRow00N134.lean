module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache134
import all Strichartz.Finite31AnalyticCache134
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N134
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_78_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 56 Cache134.coefficients Cache134.words=true := by decide +kernel
theorem rect_78_56 : (row 0).Rect 78 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 56
    (by decide) (by decide) (by decide) Cache134.coefficients Cache134.words
    Cache134.coefficients_checked Cache134.words_checked check_78_56
theorem check_77_57 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 57 Cache134.coefficients Cache134.words=true := by decide +kernel
theorem rect_77_57 : (row 0).Rect 77 57 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 57
    (by decide) (by decide) (by decide) Cache134.coefficients Cache134.words
    Cache134.coefficients_checked Cache134.words_checked check_77_57
theorem check_76_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 58 Cache134.coefficients Cache134.words=true := by decide +kernel
theorem rect_76_58 : (row 0).Rect 76 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 58
    (by decide) (by decide) (by decide) Cache134.coefficients Cache134.words
    Cache134.coefficients_checked Cache134.words_checked check_76_58
theorem check_75_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 75 59 Cache134.coefficients Cache134.words=true := by decide +kernel
theorem rect_75_59 : (row 0).Rect 75 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 75 59
    (by decide) (by decide) (by decide) Cache134.coefficients Cache134.words
    Cache134.coefficients_checked Cache134.words_checked check_75_59
theorem check_74_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 60 Cache134.coefficients Cache134.words=true := by decide +kernel
theorem rect_74_60 : (row 0).Rect 74 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 60
    (by decide) (by decide) (by decide) Cache134.coefficients Cache134.words
    Cache134.coefficients_checked Cache134.words_checked check_74_60
end Strichartz.Med.Finite31.Row00N134
