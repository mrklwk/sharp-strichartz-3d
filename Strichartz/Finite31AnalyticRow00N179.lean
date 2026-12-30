module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache179
import all Strichartz.Finite31AnalyticCache179
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N179
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_102_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 77 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_102_77 : (row 0).Rect 102 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 77
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_102_77
theorem check_101_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 78 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_101_78 : (row 0).Rect 101 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 78
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_101_78
theorem check_100_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 79 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_100_79 : (row 0).Rect 100 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 79
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_100_79
theorem check_99_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 80 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_99_80 : (row 0).Rect 99 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 80
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_99_80
theorem check_98_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 81 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_98_81 : (row 0).Rect 98 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 81
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_98_81
theorem check_97_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 82 Cache179.coefficients Cache179.words=true := by decide +kernel
theorem rect_97_82 : (row 0).Rect 97 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 82
    (by decide) (by decide) (by decide) Cache179.coefficients Cache179.words
    Cache179.coefficients_checked Cache179.words_checked check_97_82
end Strichartz.Med.Finite31.Row00N179
