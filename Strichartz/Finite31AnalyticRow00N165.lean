module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache165
import all Strichartz.Finite31AnalyticCache165
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N165
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_95_70 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 70 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_95_70 : (row 0).Rect 95 70 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 70
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_95_70
theorem check_94_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 71 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_94_71 : (row 0).Rect 94 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 71
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_94_71
theorem check_93_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 72 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_93_72 : (row 0).Rect 93 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 72
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_93_72
theorem check_92_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 73 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_92_73 : (row 0).Rect 92 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 73
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_92_73
theorem check_91_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 74 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_91_74 : (row 0).Rect 91 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 74
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_91_74
theorem check_90_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 75 Cache165.coefficients Cache165.words=true := by decide +kernel
theorem rect_90_75 : (row 0).Rect 90 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 75
    (by decide) (by decide) (by decide) Cache165.coefficients Cache165.words
    Cache165.coefficients_checked Cache165.words_checked check_90_75
end Strichartz.Med.Finite31.Row00N165
