module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache115
import all Strichartz.Finite31AnalyticCache115
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N115
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_68_47 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 47 Cache115.coefficients Cache115.words=true := by decide +kernel
theorem rect_68_47 : (row 0).Rect 68 47 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 47
    (by decide) (by decide) (by decide) Cache115.coefficients Cache115.words
    Cache115.coefficients_checked Cache115.words_checked check_68_47
theorem check_67_48 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 67 48 Cache115.coefficients Cache115.words=true := by decide +kernel
theorem rect_67_48 : (row 0).Rect 67 48 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 67 48
    (by decide) (by decide) (by decide) Cache115.coefficients Cache115.words
    Cache115.coefficients_checked Cache115.words_checked check_67_48
theorem check_66_49 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 66 49 Cache115.coefficients Cache115.words=true := by decide +kernel
theorem rect_66_49 : (row 0).Rect 66 49 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 66 49
    (by decide) (by decide) (by decide) Cache115.coefficients Cache115.words
    Cache115.coefficients_checked Cache115.words_checked check_66_49
theorem check_65_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 65 50 Cache115.coefficients Cache115.words=true := by decide +kernel
theorem rect_65_50 : (row 0).Rect 65 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 65 50
    (by decide) (by decide) (by decide) Cache115.coefficients Cache115.words
    Cache115.coefficients_checked Cache115.words_checked check_65_50
end Strichartz.Med.Finite31.Row00N115
