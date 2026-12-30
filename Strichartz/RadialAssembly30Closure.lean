module

public import Strichartz.RadialAssembly30Scalar
import all Strichartz.RadialAssembly30Scalar
public import Strichartz.RadialDensityTransport30Arc
import all Strichartz.RadialDensityTransport30Arc

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Complete analytic reduction of the actual radial time bound to the
explicit finite scalar certificate interface. All symmetry and witness
transport premises have now been discharged by physical proofs. -/
noncomputable section
namespace Strichartz.Free.Gauss

theorem radialTimeBounds_of_scalar (h : ScalarBoxCertificates) : RadialTimeBounds :=
  radialTimeBounds_of_pureOrdered ProductSymmetry.chirpArcTransport
    ProductSymmetry.timeShiftArcTransport ProductSymmetry.weylArcTransport (pureOrdered_of_scalar h)

theorem timeBounds_of_scalar (h : ScalarBoxCertificates) : TimeBounds :=
  time_bounds_of_radial (radialTimeBounds_of_scalar h)

end Strichartz.Free.Gauss
