module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache168
import all Strichartz.Finite31AnalyticCache168
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N168
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_96_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 72 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_96_72 : (row 0).Rect 96 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 72
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_96_72
theorem check_95_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 73 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_95_73 : (row 0).Rect 95 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 73
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_95_73
theorem check_94_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 74 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_94_74 : (row 0).Rect 94 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 74
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_94_74
theorem check_93_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 75 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_93_75 : (row 0).Rect 93 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 75
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_93_75
theorem check_92_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 76 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_92_76 : (row 0).Rect 92 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 76
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_92_76
theorem check_91_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 91 77 Cache168.coefficients Cache168.words=true := by decide +kernel
theorem rect_91_77 : (row 0).Rect 91 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 91 77
    (by decide) (by decide) (by decide) Cache168.coefficients Cache168.words
    Cache168.coefficients_checked Cache168.words_checked check_91_77
end Strichartz.Med.Finite31.Row00N168
