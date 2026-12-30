module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import all Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A countable orthonormal family of eigenvectors off the kernel

Index each nonzero eigenspace by a finite orthonormal basis. The union
is countable by separability. Compactness and symmetry imply that every
vector orthogonal to the family belongs to the kernel.
-/
noncomputable section
open Module Module.End
open scoped InnerProductSpace
namespace Strichartz.Svd

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [TopologicalSpace.SeparableSpace A]

theorem countable {ι : Type} {e : ι → A} (he : Orthonormal ℂ e) : Countable ι := by
  let s := fun i => Metric.ball (e i) (1/2)
  refine Pairwise.countable_of_isOpen_disjoint (s := s) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨e i,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have hh := norm_inner_le_norm (𝕜 := ℂ) (e i) (e i - e j)
  rw [inner_sub_right,he.inner_eq_zero hij,sub_zero,inner_self_eq_norm_sq_to_K,
    he.norm_eq_one] at hh
  norm_num at hh ⊢
  exact hh

omit [TopologicalSpace.SeparableSpace A] in
private theorem orthogonal_basis {W : Submodule ℂ A} {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ W) (u : A) (hu : ∀ i, ⟪(b i : A),u⟫_ℂ = 0)
    (x : W) : ⟪(x : A),u⟫_ℂ = 0 := by
  rw [← b.sum_repr' x,Submodule.coe_sum,sum_inner]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Submodule.coe_smul_of_tower,inner_smul_left,hu,mul_zero]

variable [CompleteSpace A]

theorem eigen (S : A →L[ℂ] A) (hc : IsCompactOperator S) (hs : S.IsSymmetric) :
    ∃ (ι : Type) (_ : Countable ι) (e : ι → A) (d : ι → ℂ),
      Orthonormal ℂ e ∧ (∀ i, d i ≠ 0) ∧ (∀ i, S (e i) = d i • e i) ∧
        (∀ u, (∀ i, ⟪e i,u⟫_ℂ = 0) → S u = 0) := by
  let M := {z : ℂ // z ≠ 0}
  let V := fun z : M => eigenspace S.toLinearMap (z : ℂ)
  haveI hfin : ∀ z : M, FiniteDimensional ℂ (V z) :=
    fun z => ContinuousLinearMap.finite_dimensional_eigenspace hc z.val z.property
  let b := fun z : M => stdOrthonormalBasis ℂ (V z)
  let ι := Σ z : M, Fin (finrank ℂ (V z))
  let e : ι → A := fun i => (b i.1 i.2 : A)
  have ho : Orthonormal ℂ e :=
    (hs.orthogonalFamily_eigenspaces.comp (show Function.Injective (Subtype.val : M → ℂ) from
      Subtype.val_injective)).orthonormal_sigma_orthonormal
        (v_family := fun z => b z) fun z => (b z).orthonormal
  refine ⟨ι,countable ho,e,fun i => i.1.val,ho,fun i => i.1.property,?_,?_⟩
  · intro i
    exact mem_eigenspace_iff.mp (b i.1 i.2).property
  intro u hu
  have hle : (⨆ z, eigenspace S.toLinearMap z) ≤ (ℂ ∙ S u)ᗮ := by
    refine iSup_le fun z x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    change ⟪x,S.toLinearMap u⟫_ℂ = 0
    rw [← hs,mem_eigenspace_iff.mp hx,inner_smul_left]
    by_cases hz : z = 0
    · simp [hz]
    have hh : ⟪x,u⟫_ℂ = 0 :=
      orthogonal_basis (b ⟨z,hz⟩) u (fun i => hu ⟨⟨z,hz⟩,i⟩) ⟨x,hx⟩
    rw [hh,mul_zero]
  have hu' : S u ∈ (⨆ z, eigenspace S.toLinearMap z)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx)
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
    Submodule.mem_bot] at hu'
  exact hu'

end Strichartz.Svd
