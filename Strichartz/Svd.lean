module

public import Strichartz.SvdEigen
import all Strichartz.SvdEigen

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The singular vectors of a compact operator

Use the nonzero eigenspaces of the positive operator T* T. The images
of their basis vectors are pairwise orthogonal and nonzero. Their norms
are the singular values, with repetitions for multiplicity.
-/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Svd

theorem schmidt {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [CompleteSpace A] [TopologicalSpace.SeparableSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : A →L[ℂ] B) (hc : IsCompactOperator T) :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → A) (v : ι → B) (a : ι → ℝ),
      Orthonormal ℂ e ∧ Orthonormal ℂ v ∧ (∀ i, 0 < a i) ∧
      (∀ i, T (e i) = (a i:ℂ) • v i) ∧
      (∀ u, (∀ i, ⟪e i,u⟫_ℂ = 0) → T u = 0) := by
  let S := (ContinuousLinearMap.adjoint T).comp T
  have hS : IsCompactOperator S := hc.clm_comp (ContinuousLinearMap.adjoint T)
  have hr (x y : A) : ⟪x,S y⟫_ℂ = ⟪T x,T y⟫_ℂ := T.adjoint_inner_right x (T y)
  have hs : S.IsSymmetric := fun x y =>
    (T.adjoint_inner_left y (T x)).trans (hr x y).symm
  obtain ⟨ι,hi,e,d,ho,hd,he,hu⟩ := eigen S hS hs
  have hn (i : ι) : T (e i) ≠ 0 := by
    intro h
    have hz : S (e i) = 0 := by simp [S,h]
    rw [he] at hz
    exact smul_ne_zero (hd i) (ho.ne_zero i) hz
  let a := fun i => ‖T (e i)‖
  have ha (i) : 0 < a i := norm_pos_iff.mpr (hn i)
  let v := fun i => (a i:ℂ)⁻¹ • T (e i)
  refine ⟨ι,hi,e,v,a,ho,⟨?_,?_⟩,ha,?_,?_⟩
  · intro i
    exact norm_smul_inv_norm (𝕜 := ℂ) (hn i)
  · intro i j hij
    dsimp only [v]
    rw [inner_smul_left,inner_smul_right,← hr,he,inner_smul_right,ho.inner_eq_zero hij]
    simp
  · intro i
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (ha i).ne') _).symm
  · intro u h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← hr,hu u h,inner_zero_right]

end Strichartz.Svd
