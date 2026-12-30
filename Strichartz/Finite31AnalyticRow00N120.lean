module

public import Strichartz.Finite31AnalyticDegreeCache
import all Strichartz.Finite31AnalyticDegreeCache
public import Strichartz.Finite31AnalyticCache120
import all Strichartz.Finite31AnalyticCache120
public import Strichartz.Finite30DegreeRow00
import all Strichartz.Finite30DegreeRow00

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite31.Row00N120
open Free.Stability.Hermite Finite30
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem check_70_50 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 70 50 Cache120.coefficients Cache120.words=true := by decide +kernel
theorem rect_70_50 : (row 0).Rect 70 50 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 70 50
    (by decide) (by decide) (by decide) Cache120.coefficients Cache120.words
    Cache120.coefficients_checked Cache120.words_checked check_70_50
theorem check_69_51 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 69 51 Cache120.coefficients Cache120.words=true := by decide +kernel
theorem rect_69_51 : (row 0).Rect 69 51 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 69 51
    (by decide) (by decide) (by decide) Cache120.coefficients Cache120.words
    Cache120.coefficients_checked Cache120.words_checked check_69_51
theorem check_68_52 : cachedDegreeCheck (row 0) DegreeRow00.L DegreeRow00.H 68 52 Cache120.coefficients Cache120.words=true := by decide +kernel
theorem rect_68_52 : (row 0).Rect 68 52 :=
  rect_of_cachedDegree (row 0) (checked 0 (by decide))
    DegreeRow00.L DegreeRow00.H DegreeRow00.lowers 68 52
    (by decide) (by decide) (by decide) Cache120.coefficients Cache120.words
    Cache120.coefficients_checked Cache120.words_checked check_68_52
end Strichartz.Med.Finite31.Row00N120
