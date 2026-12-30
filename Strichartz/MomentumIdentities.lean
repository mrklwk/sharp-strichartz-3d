module

public import Strichartz.MomentumPolarized
import all Strichartz.MomentumPolarized
public import Strichartz.DensePlane
import all Strichartz.DensePlane
public import Strichartz.UniqueExchange
import all Strichartz.UniqueExchange
public import Strichartz.SwapCircleLaw
import all Strichartz.SwapCircleLaw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The three lower-dimensional identities for the sharp 3D problem -/
noncomputable section
namespace Strichartz.Free
open Collision

theorem plane_projection : PlaneProjection (generators Plane₂) :=
  PlaneProjection.of_dense dense_good polarized_plane

theorem line_projection : LineProjection (generators ℝ) :=
  LineProjection.of_dense dense_good polarized_line

theorem exchange_projection : ExchangeLaw circleRotation (generators Plane₂) :=
  exchangeLaw_gaussian.inverse_fourier

theorem projection_identities : ProjectionIdentities :=
  ⟨generators Plane₂,generators ℝ,circleRotation,plane_projection,line_projection,
    exchange_projection⟩

end Strichartz.Free
