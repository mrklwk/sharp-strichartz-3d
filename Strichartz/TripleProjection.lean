module

public import Strichartz.TripleTest
import all Strichartz.TripleTest
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import all Mathlib.Analysis.InnerProductSpace.Orthonormal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Symmetrized line triples

Given an orthonormal tensor family, let P be the vector obtained from a
single triple by projection onto the symmetric subspace of functions of
the sum and sum of squares. Every permutation of that triple has pairing
‖P‖² with P. Applying Bessel on the orbit gives the required bounds.
-/

namespace Strichartz
variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product suffices for complex tensors by restriction
of scalars. No global assumption of finite dimension is needed. -/
def SymmetricTriples (T : κ × κ × κ → E) (P : κ → κ → κ → E) : Prop :=
  Orthonormal ℝ T ∧ ∀ (i j k : κ),
    let p := P i j k
    inner ℝ (T (i,j,k)) p = ‖p‖^2 ∧
    inner ℝ (T (j,k,i)) p = ‖p‖^2 ∧
    inner ℝ (T (k,i,j)) p = ‖p‖^2 ∧
    inner ℝ (T (j,i,k)) p = ‖p‖^2 ∧
    inner ℝ (T (i,k,j)) p = ‖p‖^2 ∧
    inner ℝ (T (k,j,i)) p = ‖p‖^2

namespace SymmetricTriples
variable {T : κ × κ × κ → E} {P : κ → κ → κ → E}

theorem one (h : SymmetricTriples T P) (i : κ) : ‖P i i i‖^2 ≤ 1 := by
  classical
  have hb := h.1.sum_inner_products_le (P i i i) (s := {(i,i,i)})
  simp only [Finset.sum_singleton, (h.2 i i i).1, Real.norm_eq_abs, sq_abs] at hb
  nlinarith only [hb, sq_nonneg (‖P i i i‖^2-1)]

private theorem three_of_sq {a : ℝ} (h : 3*a^2 ≤ a) : a ≤ 1/3 := by
  linarith only [h, sq_nonneg (a-1/3)]

theorem three (h : SymmetricTriples T P) {i j k : κ} (hne : i ≠ j ∨ i ≠ k) :
    ‖P i j k‖^2 ≤ 1/3 := by
  classical
  obtain ⟨h₀, h₁, h₂, _⟩ := h.2 i j k
  have hb := h.1.sum_inner_products_le (P i j k) (s := {(i,j,k),(j,k,i),(k,i,j)})
  apply three_of_sq
  rcases hne with hne | hne <;>
    simp [Finset.sum_insert, hne, Ne.symm hne, h₀, h₁, h₂] at hb <;>
    linarith only [hb]

theorem six (h : SymmetricTriples T P) {i j k : κ}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : ‖P i j k‖^2 ≤ 1/6 := by
  classical
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h.2 i j k
  have hb := h.1.sum_inner_products_le (P i j k)
    (s := {(i,j,k),(j,k,i),(k,i,j),(j,i,k),(i,k,j),(k,j,i)})
  simp [Finset.sum_insert, hij, hki, hkj, Ne.symm hij, Ne.symm hki, Ne.symm hkj,
    h₀, h₁, h₂, h₃, h₄, h₅] at hb
  linarith only [hb, sq_nonneg (‖P i j k‖^2-1/6)]

/-- The triple projection identity is the remaining analytic input. -/
theorem toTripleMoments (h : SymmetricTriples T P) {w : κ → ℝ} {L : κ → κ → ℝ}
    (hs : ∀ i j, HasSum (fun k => w k * ‖P i j k‖^2) (L i j)) :
    TripleMoments w L := by
  refine ⟨fun i j k => ‖P i j k‖^2, hs, h.one, ?_, ?_, ?_⟩
  · exact fun _ _ hk => h.three (.inr hk.symm)
  · exact fun _ _ hij => ⟨h.three (.inl hij), h.three (.inl hij)⟩
  · exact fun _ _ _ hij hki hkj => h.six hij hki hkj

end SymmetricTriples
end Strichartz
