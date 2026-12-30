module

public import Strichartz.SpectralNextTwoSecondLimit
import all Strichartz.SpectralNextTwoSecondLimit
public import Strichartz.BasisOrtho
import all Strichartz.BasisOrtho

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A complete occupied angular basis of the actual planar L² space,
with exact preservation of low-degree coefficient zeros. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis ProductL2 Signed
set_option maxHeartbeats 1200000

def angularPlace (k : ℕ × ℕ) : Projection.Schur.Mode :=
  Angular.place (Angular.cart.symm k)

theorem angular_place_occupied (k : ℕ × ℕ) :
    ¬((angularPlace k).2.1=0 ∧ (angularPlace k).2.2=1) :=
  Angular.occupied _

theorem angular_place_degree (k : ℕ × ℕ) :
    2*(angularPlace k).1+(angularPlace k).2.1=k.1+k.2 := by
  have h := congrArg Sigma.fst (Angular.index_place (Angular.cart.symm k))
  exact h

theorem angular_orthonormal {a : ℂ} (ha : 0<a.re) (c d : ℂ) :
    Orthonormal ℂ (fun k => Angular.mode (shiftedBasis ha c d) (angularPlace k)) := by
  have h := (Angular.orthonormal_occupied (shifted ha c) (shifted ha d)
    (C:=(1:ℂ)) (by simp)).comp Angular.cart.symm Angular.cart.symm.injective
  have he : cartesian 1 (shifted ha c) (shifted ha d)=⇑(shiftedBasis ha c d) := by
    funext n
    simp only [cartesian,one_smul,shiftedBasis,pairBasis_apply]
  rw [he] at h
  exact h

theorem angular_total {a : ℂ} (ha : 0<a.re) (c d : ℂ) :
    (Submodule.span ℂ (Set.range
      (fun k => Angular.mode (shiftedBasis ha c d) (angularPlace k))))ᗮ=⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  apply (Angular.tight (shiftedBasis ha c d) (basis_tight _)).ext_zero
  intro m
  by_cases hm : m.2.1=0 ∧ m.2.2=1
  · simp only [Angular.mode,if_pos hm,inner_zero_right]
  · have he : angularPlace (Angular.cart (Angular.index m))=m := by
      simp only [angularPlace,Equiv.symm_apply_apply,Angular.place_index m hm]
    apply inner_eq_zero_symm.mp
    exact (Submodule.mem_orthogonal _ g).mp hg _
      (Submodule.subset_span ⟨Angular.cart (Angular.index m),by simpa only [he]⟩)

def angularBasis {a : ℂ} (ha : 0<a.re) (c d : ℂ) : HilbertBasis (ℕ × ℕ) ℂ PlaneH :=
  HilbertBasis.mkOfOrthogonalEqBot (angular_orthonormal ha c d) (angular_total ha c d)

@[simp] theorem angular_basis_apply {a : ℂ} (ha : 0<a.re) (c d : ℂ) (k : ℕ × ℕ) :
    angularBasis ha c d k=Angular.mode (shiftedBasis ha c d) (angularPlace k) := by
  simp only [angularBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem angular_mode_low {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (m : Projection.Schur.Mode) (hm : 2*m.1+m.2.1<3) :
    ⟪g,Angular.mode (shiftedBasis ha c d) m⟫_ℂ=0 := by
  unfold Angular.mode
  split_ifs
  · exact inner_zero_right _
  · rw [inner_smul_right,Angular.mix,inner_sum]
    have he : (∑ i : Fin ((Angular.index m).1+1),
        ⟪g,(Stability.Hermite.R (Angular.index m).1 i (Angular.index m).2:ℂ) •
          (Complex.I^i.val • shiftedBasis ha c d ((Angular.index m).1-i.val,i.val))⟫_ℂ)=0 := by
      apply sum_eq_zero
      intro i hi
      rw [inner_smul_right,inner_smul_right,hzero _ _ (by
        have hi' := i.isLt
        change i.val<2*m.1+m.2.1+1 at hi'
        change 2*m.1+m.2.1-i.val+i.val<3
        omega),mul_zero,mul_zero]
    rw [he,mul_zero]

theorem angular_repr_low {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (k : ℕ × ℕ) (hk : k.1+k.2<3) :
    (angularBasis ha c d).repr g k=0 := by
  rw [HilbertBasis.repr_apply_apply,angular_basis_apply]
  apply inner_eq_zero_symm.mp
  exact angular_mode_low ha c d g hzero (angularPlace k)
    (by rw [angular_place_degree]; exact hk)

end Strichartz.SpectralNextPlaneLimit
