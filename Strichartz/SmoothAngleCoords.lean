module

public import Strichartz.LinearVersion
import all Strichartz.LinearVersion
public import Strichartz.FreeGroup
import all Strichartz.FreeGroup
public import Strichartz.SpacetimeVersion
import all Strichartz.SpacetimeVersion
public import Strichartz.LensInverse
import all Strichartz.LensInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The free solution in spacetime

Choose a jointly measurable version of the Fourier evolution and transfer
it to product coordinates. All identities at fixed time are spatial
almost-everywhere statements.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

theorem coord_sq (x : Lens.Space) : ‖coord x‖^2 = radiusSq x := by
  simp [coord,WithLp.prod_norm_sq_eq_of_L2,radiusSq,sq_abs]

end Strichartz.Free
