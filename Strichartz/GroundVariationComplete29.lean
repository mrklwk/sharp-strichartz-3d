module

public import Strichartz.GroundRatioComplete29
import all Strichartz.GroundRatioComplete29
public import Strichartz.GroundHolder28
import all Strichartz.GroundHolder28
public import Strichartz.SharpXXVII
import all Strichartz.SharpXXVII

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual Gaussian source estimate closes the ground-state variation
estimate. The independent radial-time and finite-certificate hypotheses
remain explicit in the resulting sharp constant and sharp estimate. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free

namespace Decomposition
open Gauss LineScalar

theorem ground_variation_bound {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    d.GroundVariationBound p := by
  intro z hz hz'
  calc
    firstVariation (d.planeCurve p z) (lineSquare p) ≤
        (moment (d.planeCurve p z))^(1/3:ℝ)*
          sourceHeight (d.planeCurve p z) (lineSquare p) := firstVariation_holder _ _
    _ ≤ (moment (d.planeCurve p z))^(1/3:ℝ)*
        ((1-z)^(7/6:ℝ)*LineScalar.R (z/(1-z))) :=
      mul_le_mul_of_nonneg_left (d.direction_source_height_bound hp hu hz hz')
        (Real.rpow_nonneg (moment_nonneg _) _)
    _ = _ := by ring

theorem variation_bound {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    d.VariationBound p :=
  d.variation_of_ground_integral hp hu (d.ground_variation_bound hp hu)

end Decomposition

namespace Gauss

theorem ground_variation_estimates : GroundVariationEstimates := by
  intro F ι hi hn d a p hp hu _
  exact d.ground_variation_bound hp hu

theorem variation_estimates : VariationEstimates :=
  variation_estimates_of_ground ground_variation_estimates

end Gauss

open Gauss Stability.Hermite

theorem sharp_constant_after_ground_variation (ht : finiteTests=true)
    (ha : RadialTimeBounds) :
    best=ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_differentiation ht ground_variation_estimates ha

theorem sharp_estimate_after_ground_variation (ht : finiteTests=true)
    (ha : RadialTimeBounds) {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_after_differentiation ht ground_variation_estimates ha hu hs

end Strichartz.Free
