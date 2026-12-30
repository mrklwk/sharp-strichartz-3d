module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache172
import all Strichartz.Finite31AnalyticCache172
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N172
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_99_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 99 73 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_99_73 : (row 0).Rect 99 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 99 73
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_99_73
theorem check_98_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 98 74 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_98_74 : (row 0).Rect 98 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 98 74
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_98_74
theorem check_97_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 75 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_97_75 : (row 0).Rect 97 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 75
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_97_75
theorem check_96_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 76 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_96_76 : (row 0).Rect 96 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 76
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_96_76
theorem check_95_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 77 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_95_77 : (row 0).Rect 95 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 77
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_95_77
theorem check_94_78 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 78 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_94_78 : (row 0).Rect 94 78 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 78
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_94_78
theorem check_93_79 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 79 Cache172.coefficients Cache172.words=true := by decide +kernel
theorem rect_93_79 : (row 0).Rect 93 79 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 79
    (by decide) (by decide) (by decide) Cache172.coefficients Cache172.words
    Cache172.coefficients_checked Cache172.words_checked check_93_79
end Strichartz.Med.Finite31.Row00N172
