module

public import Strichartz.SpectralNextTwoAngularBasis
import all Strichartz.SpectralNextTwoAngularBasis

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rectangular occupied angular cutoffs converge in actual planar L²,
have bounded norm, and preserve all required low-degree zeros. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Signed
set_option maxHeartbeats 1200000

def angularIndex (m : Projection.Schur.Mode) : ℕ × ℕ := Angular.cart (Angular.index m)

@[simp] theorem angular_index_place (k : ℕ × ℕ) : angularIndex (angularPlace k)=k := by
  simp only [angularIndex,angularPlace,Angular.index_place,Equiv.apply_symm_apply]

theorem angular_place_index (m : Projection.Schur.Mode)
    (hm : ¬(m.2.1=0 ∧ m.2.2=1)) : angularPlace (angularIndex m)=m := by
  simp only [angularPlace,angularIndex,Equiv.symm_apply_apply,Angular.place_index m hm]

theorem angular_index_degree (m : Projection.Schur.Mode) :
    (angularIndex m).1+(angularIndex m).2=2*m.1+m.2.1 := by
  have h := (Angular.index m).2.isLt
  change (Angular.index m).1-(Angular.index m).2.val+(Angular.index m).2.val=_
  rw [Nat.sub_add_cancel (by omega)]
  rfl

def angularSectors (N : ℕ) : Finset (ℕ × Fin 2) :=
  ((range (N+1)) ×ˢ univ).filter fun d => ¬(d.1=0 ∧ d.2=1)

def angularModes (N : ℕ) : Finset Projection.Schur.Mode :=
  (range (N+1)) ×ˢ angularSectors N

def angularCut (N : ℕ) : Finset (ℕ × ℕ) := (angularModes N).image angularIndex

theorem angular_modes_occupied {N : ℕ} {m : Projection.Schur.Mode} (hm : m∈angularModes N) :
    ¬(m.2.1=0 ∧ m.2.2=1) := (mem_filter.mp (mem_product.mp hm).2).2

theorem angular_cut_mono : Monotone angularCut := by
  intro N M hNM
  apply image_subset_image
  intro m hm
  simp only [angularModes,angularSectors,mem_product,mem_range,mem_filter,mem_univ,and_true] at hm ⊢
  exact ⟨by omega,⟨by omega,hm.2.2⟩⟩

theorem angular_cut_tendsto : Tendsto angularCut atTop atTop := by
  apply angular_cut_mono.tendsto_atTop_finset
  intro k
  let m := angularPlace k
  refine ⟨max m.1 m.2.1,mem_image.mpr ⟨m,?_,angular_index_place k⟩⟩
  simp only [angularModes,angularSectors,mem_product,mem_range,mem_filter,mem_univ,and_true]
  exact ⟨by omega,by omega,angular_place_occupied k⟩

def angularPartial {a : ℂ} (ha : 0<a.re) (c d : ℂ) (N : ℕ) (g : PlaneH) : PlaneH :=
  ∑ k∈angularCut N,(angularBasis ha c d).repr g k • angularBasis ha c d k

theorem angular_partial_tendsto {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Tendsto (fun N => angularPartial ha c d N g) atTop (𝓝 g) :=
  ((angularBasis ha c d).hasSum_repr g).comp angular_cut_tendsto

theorem angular_partial_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (N : ℕ) (g : PlaneH) :
    ‖angularPartial ha c d N g‖≤‖g‖ := by
  let b := angularBasis ha c d
  have he : ‖angularPartial ha c d N g‖^2=∑ k∈angularCut N,‖b.repr g k‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ]
    unfold angularPartial
    rw [b.orthonormal.inner_sum]
    change (∑ k∈angularCut N,conj (b.repr g k)*b.repr g k).re=_
    simp only [Complex.conj_mul',Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]
  have hb := b.orthonormal.sum_inner_products_le g (s:=angularCut N)
  have hsq : ‖angularPartial ha c d N g‖^2≤‖g‖^2 := by
    rw [he]
    simpa only [HilbertBasis.repr_apply_apply] using hb
  nlinarith [norm_nonneg (angularPartial ha c d N g),norm_nonneg g]

def angularCoefficients {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (j : ℕ × Fin 2) (n : ℕ) : ℂ :=
  (angularBasis ha c d).repr g (angularIndex (n,j))

theorem angular_partial_expansion {a : ℂ} (ha : 0<a.re) (c d : ℂ) (N : ℕ) (g : PlaneH) :
    angularPartial ha c d N g=
      ∑ j∈angularSectors N,∑ n∈range (N+1),angularCoefficients ha c d g j n •
        Angular.mode (shiftedBasis ha c d) (n,j) := by
  unfold angularPartial angularCut
  rw [sum_image (fun i hi j hj hij => by
    rw [←angular_place_index i (angular_modes_occupied hi),
      ←angular_place_index j (angular_modes_occupied hj),hij])]
  have he (m : Projection.Schur.Mode) (hm : m∈angularModes N) :
      angularBasis ha c d (angularIndex m)=Angular.mode (shiftedBasis ha c d) m := by
    rw [angular_basis_apply,angular_place_index m (angular_modes_occupied hm)]
  simp_rw [sum_congr rfl (fun m hm => congrArg
    (fun v : PlaneH => (angularBasis ha c d).repr g (angularIndex m) • v) (he m hm))]
  rw [angularModes,sum_product,sum_comm]
  rfl

theorem angular_coefficients_low {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (j : ℕ × Fin 2) (n : ℕ) (hn : 2*n+j.1≤2) :
    angularCoefficients ha c d g j n=0 := by
  exact angular_repr_low ha c d g hzero (angularIndex (n,j))
    (by rw [angular_index_degree]; change 2*n+j.1<3; omega)

end Strichartz.SpectralNextPlaneLimit
