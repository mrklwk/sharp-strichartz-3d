module

public import Strichartz.RadialTimeComplete30
import all Strichartz.RadialTimeComplete30
public import Strichartz.GroundVariationComplete29
import all Strichartz.GroundVariationComplete29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The radial hypotheses are discharged. The Hermite finite matrix
certificates remain an explicit hypothesis of this theorem. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

theorem sharp_constant_after_radial
    (hm : Stability.Hermite.finiteTests=true) :
    best=ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_ground_variation hm
    Stability.SixProbe.RadialEndpoint30.CompleteCells.radial_time_bounds

theorem sharp_estimate_after_radial
    (hm : Stability.Hermite.finiteTests=true)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_after_ground_variation hm
    Stability.SixProbe.RadialEndpoint30.CompleteCells.radial_time_bounds hu hs

end Strichartz.Free
