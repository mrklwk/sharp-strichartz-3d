module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache178
import all Strichartz.Finite31AnalyticCache178
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N178
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_102_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 102 76 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_102_76 : (row 0).Rect 102 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 102 76
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_102_76
theorem check_101_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 77 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_101_77 : (row 0).Rect 101 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 77
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_101_77
theorem check_100_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 78 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_100_78 : (row 0).Rect 100 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 78
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_100_78
theorem check_99_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 79 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_99_79 : (row 0).Rect 99 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 79
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_99_79
theorem check_98_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 80 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_98_80 : (row 0).Rect 98 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 80
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_98_80
theorem check_97_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 81 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_97_81 : (row 0).Rect 97 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 81
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_97_81
theorem check_96_82 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 82 Cache178.coefficients Cache178.words=true := by decide +kernel
theorem rect_96_82 : (row 0).Rect 96 82 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 82
    (by decide) (by decide) (by decide) Cache178.coefficients Cache178.words
    Cache178.coefficients_checked Cache178.words_checked check_96_82
end Strichartz.Med.Finite31.Row00N178
