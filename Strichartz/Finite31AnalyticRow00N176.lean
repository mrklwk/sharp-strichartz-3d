module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache176
import all Strichartz.Finite31AnalyticCache176
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N176
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_101_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 101 75 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_101_75 : (row 0).Rect 101 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 101 75
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_101_75
theorem check_100_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 76 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_100_76 : (row 0).Rect 100 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 76
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_100_76
theorem check_99_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 77 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_99_77 : (row 0).Rect 99 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 77
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_99_77
theorem check_98_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 78 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_98_78 : (row 0).Rect 98 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 78
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_98_78
theorem check_97_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 79 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_97_79 : (row 0).Rect 97 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 79
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_97_79
theorem check_96_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 80 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_96_80 : (row 0).Rect 96 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 80
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_96_80
theorem check_95_81 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 81 Cache176.coefficients Cache176.words=true := by decide +kernel
theorem rect_95_81 : (row 0).Rect 95 81 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 81
    (by decide) (by decide) (by decide) Cache176.coefficients Cache176.words
    Cache176.coefficients_checked Cache176.words_checked check_95_81
end Strichartz.Med.Finite31.Row00N176
