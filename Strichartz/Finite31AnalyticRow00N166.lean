module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache166
import all Strichartz.Finite31AnalyticCache166
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N166
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_95_71 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 71 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_95_71 : (row 0).Rect 95 71 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 71
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_95_71
theorem check_94_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 72 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_94_72 : (row 0).Rect 94 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 72
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_94_72
theorem check_93_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 73 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_93_73 : (row 0).Rect 93 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 73
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_93_73
theorem check_92_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 74 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_92_74 : (row 0).Rect 92 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 74
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_92_74
theorem check_91_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 75 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_91_75 : (row 0).Rect 91 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 75
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_91_75
theorem check_90_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 90 76 Cache166.coefficients Cache166.words=true := by decide +kernel
theorem rect_90_76 : (row 0).Rect 90 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 90 76
    (by decide) (by decide) (by decide) Cache166.coefficients Cache166.words
    Cache166.coefficients_checked Cache166.words_checked check_90_76
end Strichartz.Med.Finite31.Row00N166
