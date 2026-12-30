module

public import Strichartz.BasisPairTensor
import all Strichartz.BasisPairTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A total family in each component gives a total family of products.
We use this twice to test a two-particle vector against four coherent
parameters. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.ProductL2
variable {α β ι κ : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

theorem total_products (P : ι → Lp ℂ 2 μ) (R : κ → Lp ℂ 2 ν)
    (hp : ∀ x, (∀ i, ⟪x,P i⟫_ℂ = 0) → x = 0)
    (hr : ∀ y, (∀ j, ⟪y,R j⟫_ℂ = 0) → y = 0)
    (F : Lp ℂ 2 (μ.prod ν)) (hf : ∀ i j, ⟪F,tensor (P i) (R j)⟫_ℂ = 0) :
    F = 0 := by
  have he (j : κ) (x : Lp ℂ 2 μ) : ⟪F,tensor x (R j)⟫_ℂ = 0 := by
    let L := (((tensorMap μ ν).flip (R j)).mkContinuous ‖R j‖
        (fun a => (norm_tensor a (R j)).trans_le (mul_comm _ _).le))
    have h (z : Lp ℂ 2 μ) : ⟪L.adjoint F,z⟫_ℂ = ⟪F,tensor z (R j)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    have hz := hp (L.adjoint F) (fun i => (h _).trans (hf i j))
    rw [← h,hz,inner_zero_left]
  apply tensor_ext_zero
  intro x y
  let L := (tensorMap μ ν x).mkContinuous ‖x‖ (fun z => (norm_tensor x z).le)
  have h (z : Lp ℂ 2 ν) : ⟪L.adjoint F,z⟫_ℂ = ⟪F,tensor x z⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hz := hr (L.adjoint F) (fun j => (h _).trans (he j x))
  rw [inner_eq_zero_symm,← h,hz,inner_zero_left]

end Strichartz.ProductL2
