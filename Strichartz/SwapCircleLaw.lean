module

public import Strichartz.SwapCircle
import all Strichartz.SwapCircle
public import Strichartz.SwapCircleAverage
import all Strichartz.SwapCircleAverage
public import Strichartz.UniqueFamily
import all Strichartz.UniqueFamily

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The spatial exchange law -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

theorem exchangeLaw_of_pair_family {S : Set PlaneH}
    (h : Collision.Family (volume.prod volume) pairMomentum (pairSet S)) :
    ExchangeLaw circleRotation S := by
  apply ExchangeLaw.of_continuous continuous_circleRotation
  intro p q r s a b c d
  simp only [exchangeCoeff_circle]
  refine Eq.trans (integral_const_mul (μ := angle) (⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ)
    (fun θ => ⟪tensor p q,circleTwist θ (tensor r s)⟫_ℂ)) ?_
  exact congrArg (fun w : ℂ => ⟪a,c⟫_ℂ * ⟪b,d⟫_ℂ * w)
    (circle_pair_averaged h (tensor p q) (tensor r s))

theorem exchangeLaw_gaussian : ExchangeLaw circleRotation (gaussianSet Plane₂) :=
  exchangeLaw_of_pair_family (gaussianPair_family Plane₂)

end Strichartz.Free
