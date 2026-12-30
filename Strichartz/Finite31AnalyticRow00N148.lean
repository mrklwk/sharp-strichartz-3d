module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache148
import all Strichartz.Finite31AnalyticCache148
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N148
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_86_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 86 62 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_86_62 : (row 0).Rect 86 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 86 62
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_86_62
theorem check_85_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 63 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_85_63 : (row 0).Rect 85 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 63
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_85_63
theorem check_84_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 64 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_84_64 : (row 0).Rect 84 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 64
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_84_64
theorem check_83_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 65 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_83_65 : (row 0).Rect 83 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 65
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_83_65
theorem check_82_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 66 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_82_66 : (row 0).Rect 82 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 66
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_82_66
theorem check_81_67 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 67 Cache148.coefficients Cache148.words=true := by decide +kernel
theorem rect_81_67 : (row 0).Rect 81 67 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 67
    (by decide) (by decide) (by decide) Cache148.coefficients Cache148.words
    Cache148.coefficients_checked Cache148.words_checked check_81_67
end Strichartz.Med.Finite31.Row00N148
