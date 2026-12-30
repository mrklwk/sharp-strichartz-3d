module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Subspace
import all Mathlib.Analysis.InnerProductSpace.Subspace

import all Init.Data.Nat.Fold

@[expose] public section

namespace Strichartz.Space
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem orthogonal_energy {a : ι → ℂ} {e : ι → H} {x : H}
    (ho : Orthonormal ℂ e) (he : HasSum (fun i => a i • e i) x) :
    HasSum (fun i => ‖a i‖^2) (‖x‖^2) := by
  have h (s : Finset ι) : ‖∑ i ∈ s, a i • e i‖^2 = ∑ i ∈ s, ‖a i‖^2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H,ho.inner_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RCLike.conj_mul]
    norm_cast
  unfold HasSum at he ⊢
  simpa only [h] using he.norm.pow 2

end Strichartz.Space
