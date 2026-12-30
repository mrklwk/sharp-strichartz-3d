module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache169
import all Strichartz.Finite31AnalyticCache169
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N169
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_97_72 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 97 72 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_97_72 : (row 0).Rect 97 72 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 97 72
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_97_72
theorem check_96_73 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 96 73 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_96_73 : (row 0).Rect 96 73 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 96 73
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_96_73
theorem check_95_74 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 95 74 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_95_74 : (row 0).Rect 95 74 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 95 74
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_95_74
theorem check_94_75 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 94 75 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_94_75 : (row 0).Rect 94 75 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 94 75
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_94_75
theorem check_93_76 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 93 76 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_93_76 : (row 0).Rect 93 76 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 93 76
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_93_76
theorem check_92_77 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 92 77 Cache169.coefficients Cache169.words=true := by decide +kernel
theorem rect_92_77 : (row 0).Rect 92 77 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 92 77
    (by decide) (by decide) (by decide) Cache169.coefficients Cache169.words
    Cache169.coefficients_checked Cache169.words_checked check_92_77
end Strichartz.Med.Finite31.Row00N169
