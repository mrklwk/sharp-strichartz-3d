module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache126
import all Strichartz.Finite31AnalyticCache126
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N126
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_74_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 74 52 Cache126.coefficients Cache126.words=true := by decide +kernel
theorem rect_74_52 : (row 0).Rect 74 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 74 52
    (by decide) (by decide) (by decide) Cache126.coefficients Cache126.words
    Cache126.coefficients_checked Cache126.words_checked check_74_52
theorem check_73_53 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 73 53 Cache126.coefficients Cache126.words=true := by decide +kernel
theorem rect_73_53 : (row 0).Rect 73 53 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 73 53
    (by decide) (by decide) (by decide) Cache126.coefficients Cache126.words
    Cache126.coefficients_checked Cache126.words_checked check_73_53
theorem check_72_54 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 72 54 Cache126.coefficients Cache126.words=true := by decide +kernel
theorem rect_72_54 : (row 0).Rect 72 54 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 72 54
    (by decide) (by decide) (by decide) Cache126.coefficients Cache126.words
    Cache126.coefficients_checked Cache126.words_checked check_72_54
theorem check_71_55 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 71 55 Cache126.coefficients Cache126.words=true := by decide +kernel
theorem rect_71_55 : (row 0).Rect 71 55 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 71 55
    (by decide) (by decide) (by decide) Cache126.coefficients Cache126.words
    Cache126.coefficients_checked Cache126.words_checked check_71_55
end Strichartz.Med.Finite31.Row00N126
