module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache175
import all Strichartz.Finite31AnalyticCache175
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N175
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_100_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 75 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_100_75 : (row 0).Rect 100 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 75
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_100_75
theorem check_99_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 76 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_99_76 : (row 0).Rect 99 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 76
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_99_76
theorem check_98_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 77 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_98_77 : (row 0).Rect 98 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 77
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_98_77
theorem check_97_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 78 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_97_78 : (row 0).Rect 97 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 78
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_97_78
theorem check_96_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 79 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_96_79 : (row 0).Rect 96 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 79
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_96_79
theorem check_95_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 80 Cache175.coefficients Cache175.words=true := by decide +kernel
theorem rect_95_80 : (row 0).Rect 95 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 80
    (by decide) (by decide) (by decide) Cache175.coefficients Cache175.words
    Cache175.coefficients_checked Cache175.words_checked check_95_80
end Strichartz.Med.Finite31.Row00N175
