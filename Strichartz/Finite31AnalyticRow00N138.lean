module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache138
import all Strichartz.Finite31AnalyticCache138
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N138
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_80_58 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 58 Cache138.coefficients Cache138.words=true := by decide +kernel
theorem rect_80_58 : (row 0).Rect 80 58 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 58
    (by decide) (by decide) (by decide) Cache138.coefficients Cache138.words
    Cache138.coefficients_checked Cache138.words_checked check_80_58
theorem check_79_59 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 59 Cache138.coefficients Cache138.words=true := by decide +kernel
theorem rect_79_59 : (row 0).Rect 79 59 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 59
    (by decide) (by decide) (by decide) Cache138.coefficients Cache138.words
    Cache138.coefficients_checked Cache138.words_checked check_79_59
theorem check_78_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 60 Cache138.coefficients Cache138.words=true := by decide +kernel
theorem rect_78_60 : (row 0).Rect 78 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 60
    (by decide) (by decide) (by decide) Cache138.coefficients Cache138.words
    Cache138.coefficients_checked Cache138.words_checked check_78_60
theorem check_77_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 77 61 Cache138.coefficients Cache138.words=true := by decide +kernel
theorem rect_77_61 : (row 0).Rect 77 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 77 61
    (by decide) (by decide) (by decide) Cache138.coefficients Cache138.words
    Cache138.coefficients_checked Cache138.words_checked check_77_61
theorem check_76_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 76 62 Cache138.coefficients Cache138.words=true := by decide +kernel
theorem rect_76_62 : (row 0).Rect 76 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 76 62
    (by decide) (by decide) (by decide) Cache138.coefficients Cache138.words
    Cache138.coefficients_checked Cache138.words_checked check_76_62
end Strichartz.Med.Finite31.Row00N138
