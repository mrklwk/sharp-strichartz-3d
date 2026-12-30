module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic

import all Init.Data.Nat.Fold

@[expose] public section

/-! The correction multiplier, separated from the replacement estimates
so its analytic cancellation can be proved independently. -/
noncomputable section
namespace Strichartz.Schmidt.Replace

def correction (v : ℝ) := ((-640152)*v^1*(1-v)^8 +
    (3148704)*v^2*(1-v)^7 +
    (-12622764)*v^3*(1-v)^6 +
    (17744454)*v^4*(1-v)^5 +
    (-9666594)*v^5*(1-v)^4 +
    (6206088)*v^6*(1-v)^3 +
    (1139904)*v^7*(1-v)^2 +
    (568620)*v^8*(1-v)^1 +
    (75050)*v^9*(1-v)^0)/100000

end Strichartz.Schmidt.Replace
