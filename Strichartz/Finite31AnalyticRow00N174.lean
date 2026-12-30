module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache174
import all Strichartz.Finite31AnalyticCache174
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N174
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_100_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 100 74 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_100_74 : (row 0).Rect 100 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 100 74
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_100_74
theorem check_99_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 75 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_99_75 : (row 0).Rect 99 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 75
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_99_75
theorem check_98_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 76 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_98_76 : (row 0).Rect 98 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 76
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_98_76
theorem check_97_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 77 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_97_77 : (row 0).Rect 97 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 77
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_97_77
theorem check_96_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 78 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_96_78 : (row 0).Rect 96 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 78
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_96_78
theorem check_95_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 79 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_95_79 : (row 0).Rect 95 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 79
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_95_79
theorem check_94_80 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 80 Cache174.coefficients Cache174.words=true := by decide +kernel
theorem rect_94_80 : (row 0).Rect 94 80 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 80
    (by decide) (by decide) (by decide) Cache174.coefficients Cache174.words
    Cache174.coefficients_checked Cache174.words_checked check_94_80
end Strichartz.Med.Finite31.Row00N174
