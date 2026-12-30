module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache147
import all Strichartz.Finite31AnalyticCache147
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N147
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_85_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 85 62 Cache147.coefficients Cache147.words=true := by decide +kernel
theorem rect_85_62 : (row 0).Rect 85 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 85 62
    (by decide) (by decide) (by decide) Cache147.coefficients Cache147.words
    Cache147.coefficients_checked Cache147.words_checked check_85_62
theorem check_84_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 84 63 Cache147.coefficients Cache147.words=true := by decide +kernel
theorem rect_84_63 : (row 0).Rect 84 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 84 63
    (by decide) (by decide) (by decide) Cache147.coefficients Cache147.words
    Cache147.coefficients_checked Cache147.words_checked check_84_63
theorem check_83_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 83 64 Cache147.coefficients Cache147.words=true := by decide +kernel
theorem rect_83_64 : (row 0).Rect 83 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 83 64
    (by decide) (by decide) (by decide) Cache147.coefficients Cache147.words
    Cache147.coefficients_checked Cache147.words_checked check_83_64
theorem check_82_65 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 65 Cache147.coefficients Cache147.words=true := by decide +kernel
theorem rect_82_65 : (row 0).Rect 82 65 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 65
    (by decide) (by decide) (by decide) Cache147.coefficients Cache147.words
    Cache147.coefficients_checked Cache147.words_checked check_82_65
theorem check_81_66 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 66 Cache147.coefficients Cache147.words=true := by decide +kernel
theorem rect_81_66 : (row 0).Rect 81 66 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 66
    (by decide) (by decide) (by decide) Cache147.coefficients Cache147.words
    Cache147.coefficients_checked Cache147.words_checked check_81_66
end Strichartz.Med.Finite31.Row00N147
