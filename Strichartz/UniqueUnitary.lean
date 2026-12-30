module

public import Strichartz.UniqueTransfer
import all Strichartz.UniqueTransfer
public import Strichartz.ProductL2
import all Strichartz.ProductL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A common unitary on the input factors preserves projected Gram entries

There is no need to choose a unitary on the ambient product space.
We only use Gram identities for elementary tensors.
-/
noncomputable section
open MeasureTheory Strichartz.ProductL2
open scoped InnerProductSpace
namespace Strichartz.Free.Collision

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem unitary_pair (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (S : Set (Lp ℂ 2 μ))
    (p q r s : Lp ℂ 2 μ) :
    ⟪proj ((fun v : Lp ℂ 2 μ => tensor v v) '' S) (tensor p q),
      proj ((fun v : Lp ℂ 2 μ => tensor v v) '' S) (tensor r s)⟫_ℂ =
    ⟪proj ((fun v : Lp ℂ 2 μ => tensor v v) '' (U '' S)) (tensor (U p) (U q)),
      proj ((fun v : Lp ℂ 2 μ => tensor v v) '' (U '' S)) (tensor (U r) (U s))⟫_ℂ := by
  let A := fun v : Lp ℂ 2 μ => tensor v v
  let B := fun v : Lp ℂ 2 μ => tensor (U v) (U v)
  have H (x y : Lp ℂ 2 μ) : Matched S A B (tensor x y) (tensor (U x) (U y)) := by
    intro i _
    simp only [A,B,inner_tensor,U.inner_map_map]
  rw [Set.image_image]
  exact projection_gram (fun i _ => H i i) (H p q) (H r s)

theorem unitary_triple (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (S : Set (Lp ℂ 2 μ))
    (p q r s t u : Lp ℂ 2 μ) :
    ⟪proj ((fun v : Lp ℂ 2 μ => tensor v (tensor v v)) '' S) (tensor p (tensor q r)),
      proj ((fun v : Lp ℂ 2 μ => tensor v (tensor v v)) '' S) (tensor s (tensor t u))⟫_ℂ =
    ⟪proj ((fun v : Lp ℂ 2 μ => tensor v (tensor v v)) '' (U '' S))
        (tensor (U p) (tensor (U q) (U r))),
      proj ((fun v : Lp ℂ 2 μ => tensor v (tensor v v)) '' (U '' S))
        (tensor (U s) (tensor (U t) (U u)))⟫_ℂ := by
  let A := fun v : Lp ℂ 2 μ => tensor v (tensor v v)
  let B := fun v : Lp ℂ 2 μ => tensor (U v) (tensor (U v) (U v))
  have H (x y z : Lp ℂ 2 μ) : Matched S A B (tensor x (tensor y z))
      (tensor (U x) (tensor (U y) (U z))) := by
    intro i _
    simp only [A,B,inner_tensor,U.inner_map_map]
  rw [Set.image_image]
  exact projection_gram (fun i _ => H i i i) (H p q r) (H s t u)

end Strichartz.Free.Collision
