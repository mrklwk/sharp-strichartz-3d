module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache177
import all Strichartz.Finite31AnalyticCache177
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N177
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_101_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 76 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_101_76 : (row 0).Rect 101 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 76
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_101_76
theorem check_100_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 77 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_100_77 : (row 0).Rect 100 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 77
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_100_77
theorem check_99_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 78 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_99_78 : (row 0).Rect 99 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 78
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_99_78
theorem check_98_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 79 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_98_79 : (row 0).Rect 98 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 79
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_98_79
theorem check_97_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 80 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_97_80 : (row 0).Rect 97 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 80
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_97_80
theorem check_96_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 81 Cache177.coefficients Cache177.words=true := by decide +kernel
theorem rect_96_81 : (row 0).Rect 96 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 81
    (by decide) (by decide) (by decide) Cache177.coefficients Cache177.words
    Cache177.coefficients_checked Cache177.words_checked check_96_81
end Strichartz.Med.Finite31.Row00N177
