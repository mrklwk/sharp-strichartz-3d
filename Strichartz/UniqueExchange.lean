module

public import Strichartz.UniqueSwap
import all Strichartz.UniqueSwap
public import Strichartz.UniqueUnitary
import all Strichartz.UniqueUnitary
public import Strichartz.ExchangeLaw
import all Strichartz.ExchangeLaw
public import Strichartz.RotateFourier
import all Strichartz.RotateFourier
public import Strichartz.FactorFlowFourier
import all Strichartz.FactorFlowFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exchange in the Fourier and physical representations -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open ProductL2 Lens

def splitFourier : SplitH ≃ₗᵢ[ℂ] SplitH :=
  (joinL2.trans fourier).trans joinL2.symm

theorem splitFourier_tensor (p : PlaneH) (x : LineH) :
    splitFourier (tensor p x) =
      tensor (DimFlow.fourier Plane₂ p) (DimFlow.fourier ℝ x) := by
  change joinL2.symm (fourier (separatedInput p x)) = _
  rw [fourier_factor,separatedInput,joinL2.symm_apply_apply]

theorem splitFourier_rotate (B : Rotation) (p : PlaneH) (x : LineH) :
    splitFourier (joinL2.symm (rotate B (separatedInput p x))) =
      joinL2.symm (rotate B (separatedInput (DimFlow.fourier Plane₂ p) (DimFlow.fourier ℝ x))) := by
  change joinL2.symm (fourier (joinL2 (joinL2.symm (rotate B (separatedInput p x))))) = _
  rw [joinL2.apply_symm_apply,fourier_rotate,fourier_factor]

theorem exchangeCoeff_fourier (B : Rotation) (p q r s : PlaneH) (x y z w : LineH) :
    exchangeCoeff B (DimFlow.fourier Plane₂ p) (DimFlow.fourier Plane₂ q)
      (DimFlow.fourier Plane₂ r) (DimFlow.fourier Plane₂ s)
      (DimFlow.fourier ℝ x) (DimFlow.fourier ℝ y) (DimFlow.fourier ℝ z) (DimFlow.fourier ℝ w) =
    exchangeCoeff B p q r s x y z w := by
  simp only [exchangeCoeff,← splitFourier_rotate]
  exact unitary_swap splitFourier (DimFlow.fourier Plane₂) (DimFlow.fourier ℝ)
    splitFourier_tensor _ _ _ _

theorem ExchangeLaw.of_fourier_image {A : ℝ → Rotation} {S : Set PlaneH}
    (h : ExchangeLaw A (DimFlow.fourier Plane₂ '' S)) : ExchangeLaw A S := by
  intro p q r s x y z w
  have hp : ⟪pairProj S p q,pairProj S r s⟫_ℂ =
      ⟪pairProj (DimFlow.fourier Plane₂ '' S) (DimFlow.fourier Plane₂ p) (DimFlow.fourier Plane₂ q),
        pairProj (DimFlow.fourier Plane₂ '' S) (DimFlow.fourier Plane₂ r) (DimFlow.fourier Plane₂ s)⟫_ℂ :=
    Collision.unitary_pair (DimFlow.fourier Plane₂) S p q r s
  simpa only [exchangeCoeff_fourier,LinearIsometryEquiv.inner_map_map,← hp] using
    h (DimFlow.fourier Plane₂ p) (DimFlow.fourier Plane₂ q) (DimFlow.fourier Plane₂ r)
      (DimFlow.fourier Plane₂ s) (DimFlow.fourier ℝ x) (DimFlow.fourier ℝ y)
      (DimFlow.fourier ℝ z) (DimFlow.fourier ℝ w)

theorem ExchangeLaw.inverse_fourier {A : ℝ → Rotation} {S : Set PlaneH}
    (h : ExchangeLaw A S) : ExchangeLaw A ((DimFlow.fourier Plane₂).symm '' S) := by
  apply ExchangeLaw.of_fourier_image
  rw [Set.image_image]
  simpa using h

end Strichartz.Free
