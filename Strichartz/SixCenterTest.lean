module

public import Strichartz.SixCenterFrame
import all Strichartz.SixCenterFrame
public import Strichartz.SixRadialContract
import all Strichartz.SixRadialContract

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Center and radial packets in the continuous frame -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Six
open ProductL2

def test (n : ℕ) (t : ℝ × ℝ) (p : PhaseSpace) (i : Fin 4) : Radial.Full :=
  let k := (n:ℝ)+3
  let w := family t (√k • p)
  let r := Radial.packet n 1 0 t.1 t.2
  if i = 3 then
    (↑√k:ℂ)⁻¹ • (tensor (w 3) r + tensor (w 0) (Radial.packet n (n+2) (-1) t.1 t.2))
  else tensor (w i) r

def nu := (Radial.parameters.prod (volume : Measure PhaseSpace)).withDensity
  (fun q => ENNReal.ofReal (1/(4*π*q.1.1^2)))

end Strichartz.Free.Six
