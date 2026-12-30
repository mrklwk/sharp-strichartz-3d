module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache142
import all Strichartz.Finite31AnalyticCache142
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N142
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_82_60 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 82 60 Cache142.coefficients Cache142.words=true := by decide +kernel
theorem rect_82_60 : (row 0).Rect 82 60 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 82 60
    (by decide) (by decide) (by decide) Cache142.coefficients Cache142.words
    Cache142.coefficients_checked Cache142.words_checked check_82_60
theorem check_81_61 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 81 61 Cache142.coefficients Cache142.words=true := by decide +kernel
theorem rect_81_61 : (row 0).Rect 81 61 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 81 61
    (by decide) (by decide) (by decide) Cache142.coefficients Cache142.words
    Cache142.coefficients_checked Cache142.words_checked check_81_61
theorem check_80_62 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 80 62 Cache142.coefficients Cache142.words=true := by decide +kernel
theorem rect_80_62 : (row 0).Rect 80 62 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 80 62
    (by decide) (by decide) (by decide) Cache142.coefficients Cache142.words
    Cache142.coefficients_checked Cache142.words_checked check_80_62
theorem check_79_63 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 79 63 Cache142.coefficients Cache142.words=true := by decide +kernel
theorem rect_79_63 : (row 0).Rect 79 63 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 79 63
    (by decide) (by decide) (by decide) Cache142.coefficients Cache142.words
    Cache142.coefficients_checked Cache142.words_checked check_79_63
theorem check_78_64 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 78 64 Cache142.coefficients Cache142.words=true := by decide +kernel
theorem rect_78_64 : (row 0).Rect 78 64 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 78 64
    (by decide) (by decide) (by decide) Cache142.coefficients Cache142.words
    Cache142.coefficients_checked Cache142.words_checked check_78_64
end Strichartz.Med.Finite31.Row00N142
