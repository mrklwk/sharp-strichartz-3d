module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache127
import all Strichartz.Finite31AnalyticCache127
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N127
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_74_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 53 Cache127.coefficients Cache127.words=true := by decide +kernel
theorem rect_74_53 : (row 0).Rect 74 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 53
    (by decide) (by decide) (by decide) Cache127.coefficients Cache127.words
    Cache127.coefficients_checked Cache127.words_checked check_74_53
theorem check_73_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 54 Cache127.coefficients Cache127.words=true := by decide +kernel
theorem rect_73_54 : (row 0).Rect 73 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 54
    (by decide) (by decide) (by decide) Cache127.coefficients Cache127.words
    Cache127.coefficients_checked Cache127.words_checked check_73_54
theorem check_72_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 55 Cache127.coefficients Cache127.words=true := by decide +kernel
theorem rect_72_55 : (row 0).Rect 72 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 55
    (by decide) (by decide) (by decide) Cache127.coefficients Cache127.words
    Cache127.coefficients_checked Cache127.words_checked check_72_55
theorem check_71_56 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 56 Cache127.coefficients Cache127.words=true := by decide +kernel
theorem rect_71_56 : (row 0).Rect 71 56 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 56
    (by decide) (by decide) (by decide) Cache127.coefficients Cache127.words
    Cache127.coefficients_checked Cache127.words_checked check_71_56
end Strichartz.Med.Finite31.Row00N127
