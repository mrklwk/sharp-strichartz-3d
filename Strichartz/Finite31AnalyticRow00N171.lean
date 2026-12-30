module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache171
import all Strichartz.Finite31AnalyticCache171
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N171
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_98_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 73 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_98_73 : (row 0).Rect 98 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 73
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_98_73
theorem check_97_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 74 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_97_74 : (row 0).Rect 97 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 74
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_97_74
theorem check_96_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 75 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_96_75 : (row 0).Rect 96 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 75
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_96_75
theorem check_95_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 76 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_95_76 : (row 0).Rect 95 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 76
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_95_76
theorem check_94_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 77 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_94_77 : (row 0).Rect 94 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 77
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_94_77
theorem check_93_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 78 Cache171.coefficients Cache171.words=true := by decide +kernel
theorem rect_93_78 : (row 0).Rect 93 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 78
    (by decide) (by decide) (by decide) Cache171.coefficients Cache171.words
    Cache171.coefficients_checked Cache171.words_checked check_93_78
end Strichartz.Med.Finite31.Row00N171
