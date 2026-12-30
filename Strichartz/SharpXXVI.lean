module

public import Strichartz.SharpXX
import all Strichartz.SharpXX
public import Strichartz.MultiplierBoundComplete
import all Strichartz.MultiplierBoundComplete

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The multiplier hypothesis is now supplied by a proof. The exact sharp
constant still requires the variation estimate and radial time construction. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Gauss Stability.Hermite

namespace Gauss

theorem multiplier_bound : MultiplierBound := by
  intro F ι hi hn d a p hp hd _ _ _ hu
  exact d.multiplier_bound hp (by linarith only [hd]) (by linarith only [hu])

end Gauss


theorem sharp_constant_after_multiplier (ht : finiteTests=true)
    (hb : VariationEstimates) (ha : RadialTimeBounds) :
    best=ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_centering ht hb Gauss.multiplier_bound ha

theorem sharp_estimate_after_multiplier (ht : finiteTests=true)
    (hb : VariationEstimates) (ha : RadialTimeBounds)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_after_centering ht hb Gauss.multiplier_bound ha hu hs

end Strichartz.Free
