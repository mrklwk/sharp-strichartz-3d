module

public import Strichartz.ArcRemaining
import all Strichartz.ArcRemaining
public import Strichartz.LineMomentBound
import all Strichartz.LineMomentBound
public import Strichartz.MultiplierFinite
import all Strichartz.MultiplierFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact norm remains conditional on the variation estimate,
the replacement bound and the radial time-arc construction.
The additional centering estimates are now theorems. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Gauss Stability.Hermite

theorem sharp_constant_after_centering (ht : finiteTests = true)
    (hb : VariationEstimates) (hw : MultiplierBound) (ha : RadialTimeBounds) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_projections ht hb hw (time_bounds_of_radial ha)

theorem sharp_estimate_after_centering (ht : finiteTests = true)
    (hb : VariationEstimates) (hw : MultiplierBound) (ha : RadialTimeBounds)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_after_projections ht hb hw (time_bounds_of_radial ha) hu hs

end Strichartz.Free
