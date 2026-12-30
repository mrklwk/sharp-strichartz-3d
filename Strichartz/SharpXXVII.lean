module

public import Strichartz.SharpXXVI
import all Strichartz.SharpXXVI
public import Strichartz.LineVariationIntegral
import all Strichartz.LineVariationIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The differential part of the variation hypothesis has been proved.
The remaining ground-state integral estimate and radial construction
are explicit hypotheses of the exact sharp theorem below. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Gauss Stability.Hermite

namespace Gauss

def GroundVariationEstimates :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {a : ℂ} {p : LineH}, d.BestLine a p → 0<d.miss p →
      3/4<(1-d.miss p)^2 → d.GroundVariationBound p

theorem variation_estimates_of_ground (h : GroundVariationEstimates) : VariationEstimates := by
  intro F ι hi hn d a p hp hu hm
  exact d.variation_of_ground_integral hp hu (h d hp hu hm)

end Gauss

theorem sharp_constant_after_differentiation (ht : finiteTests=true)
    (hb : GroundVariationEstimates) (ha : RadialTimeBounds) :
    best=ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_multiplier ht (variation_estimates_of_ground hb) ha

theorem sharp_estimate_after_differentiation (ht : finiteTests=true)
    (hb : GroundVariationEstimates) (ha : RadialTimeBounds)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_after_multiplier ht (variation_estimates_of_ground hb) ha hu hs

end Strichartz.Free
