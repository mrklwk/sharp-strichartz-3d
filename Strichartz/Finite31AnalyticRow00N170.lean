module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache170
import all Strichartz.Finite31AnalyticCache170
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N170
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_98_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 72 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_98_72 : (row 0).Rect 98 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 72
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_98_72
theorem check_97_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 73 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_97_73 : (row 0).Rect 97 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 73
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_97_73
theorem check_96_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 74 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_96_74 : (row 0).Rect 96 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 74
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_96_74
theorem check_95_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 75 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_95_75 : (row 0).Rect 95 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 75
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_95_75
theorem check_94_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 76 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_94_76 : (row 0).Rect 94 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 76
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_94_76
theorem check_93_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 77 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_93_77 : (row 0).Rect 93 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 77
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_93_77
theorem check_92_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 78 Cache170.coefficients Cache170.words=true := by decide +kernel
theorem rect_92_78 : (row 0).Rect 92 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 78
    (by decide) (by decide) (by decide) Cache170.coefficients Cache170.words
    Cache170.coefficients_checked Cache170.words_checked check_92_78
end Strichartz.Med.Finite31.Row00N170
