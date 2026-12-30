module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache173
import all Strichartz.Finite31AnalyticCache173
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N173
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_99_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 74 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_99_74 : (row 0).Rect 99 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 74
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_99_74
theorem check_98_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 75 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_98_75 : (row 0).Rect 98 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 75
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_98_75
theorem check_97_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 76 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_97_76 : (row 0).Rect 97 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 76
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_97_76
theorem check_96_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 77 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_96_77 : (row 0).Rect 96 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 77
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_96_77
theorem check_95_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 78 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_95_78 : (row 0).Rect 95 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 78
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_95_78
theorem check_94_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 79 Cache173.coefficients Cache173.words=true := by decide +kernel
theorem rect_94_79 : (row 0).Rect 94 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 79
    (by decide) (by decide) (by decide) Cache173.coefficients Cache173.words
    Cache173.coefficients_checked Cache173.words_checked check_94_79
end Strichartz.Med.Finite31.Row00N173
