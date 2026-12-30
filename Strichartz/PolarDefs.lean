module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Lens

def period := Ioc (-(π / 2)) (π / 2 + π)

def angle : Measure ℝ := ENNReal.ofReal (2*π)⁻¹ • volume.restrict period

instance : IsProbabilityMeasure angle := by
  constructor
  have hp := pi_pos
  rw [angle,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,period,volume_Ioc,
      ← ENNReal.ofReal_mul (by positivity),
      show (2*π)⁻¹*(π/2+π- -(π/2)) = 1 by field_simp; ring,ENNReal.ofReal_one]

end Strichartz.Lens
