module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import all Mathlib.Topology.Algebra.InfiniteSum.Real

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Summing the singleton estimates

If the common coefficient exceeds the uniform bound, each singleton forces
its planar weight to exceed the corresponding squared Schmidt coefficient.
Summing strictly then contradicts the comparison of their weighted totals.
-/
namespace Strichartz.Free.Smooth

theorem singleton_sum {ι : Type} {a b : ι → ℝ} {P M c B : ℝ} [Nonempty ι]
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hB : 0 ≤ B)
    (hp : HasSum (fun i => a i^4) P) (hm : HasSum (fun i => a i^2*b i) M)
    (hle : M ≤ P) (hs : ∀ i, c*a i^4 ≤ B*b i^2) : c ≤ B := by
  by_contra! hc
  have h (i : ι) : a i^4 < a i^2*b i := by
    have ht : B*a i^4 < B*b i^2 :=
      (mul_lt_mul_of_pos_right hc (pow_pos (ha i) 4)).trans_le (hs i)
    have hu : (a i^2)^2 < b i^2 := by
      rw [← pow_mul]
      exact lt_of_mul_lt_mul_left ht hB
    have hv := (sq_lt_sq₀ (sq_nonneg _) (hb i)).mp hu
    rw [show (4:ℕ) = 2+2 from rfl, pow_add]
    exact mul_lt_mul_of_pos_left hv (pow_pos (ha i) 2)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hle.not_gt (hasSum_lt (i := i) (fun j => (h j).le) (h i) hp hm)

end Strichartz.Free.Smooth
