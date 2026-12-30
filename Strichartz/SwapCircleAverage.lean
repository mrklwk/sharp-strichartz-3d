module

public import Strichartz.SwapCircleSpace
import all Strichartz.SwapCircleSpace
public import Strichartz.SwapCircleProjection
import all Strichartz.SwapCircleProjection
public import Strichartz.MomentumSpan
import all Strichartz.MomentumSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Average reflection projects onto functions of the two invariants -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens

theorem circle_pair_averaged
    {S : Set (Lp ℂ 2 ((volume : Measure Plane₂).prod (volume : Measure Plane₂)))}
    (hS : Collision.Family (volume.prod volume) pairMomentum S)
    (f g : Lp ℂ 2 ((volume : Measure Plane₂).prod (volume : Measure Plane₂))) :
    (∫ θ, ⟪f,Lp.compMeasurePreserving (circleReflect θ) (circleReflect_preserving θ) g⟫_ℂ ∂angle) =
      ⟪Collision.proj S f,Collision.proj S g⟫_ℂ := by
  refine OrbitMean.projection circleReflect_measurable circleReflect_preserving
    (S := S) ?_ f g ?_
  · intro h hh θ
    obtain ⟨F,_,he⟩ := hS.factors h hh
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving h (circleReflect_preserving θ),
      (circleReflect_preserving θ).quasiMeasurePreserving.ae he,he] with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans ((congrArg F (circleReflect_momentum θ x)).trans h₃.symm))
  · refine hS.total (circleMeanFn_measurable (Lp.stronglyMeasurable g).measurable) ?_
    filter_upwards [OrbitMean.mean_ae circleReflect_measurable circleReflect_preserving angle g] with x hx
    exact hx.trans (circleMeanFn_pair g x)

end Strichartz.Free
