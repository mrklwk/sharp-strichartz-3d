module

public import Strichartz.SpectralNextTwoSupport
import all Strichartz.SpectralNextTwoSupport
public import Strichartz.BasisPair
import all Strichartz.BasisPair
public import Strichartz.HermiteMovingOperator
import all Strichartz.HermiteMovingOperator

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Complete shifted Cartesian Hermite bases and bounded finite
approximants on the actual planar L² space. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis ProductL2

theorem pair_orthonormal (e f : HilbertBasis ℕ ℂ LineH) :
    Orthonormal ℂ (fun n : ℕ × ℕ => Cube.separatedInput (e n.1) (f n.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Signed.plane_inner,orthonormal_iff_ite.mp e.orthonormal,
    orthonormal_iff_ite.mp f.orthonormal]
  by_cases hi : i=k <;> by_cases hj : j=l <;> simp [hi,hj]

theorem pair_total (e f : HilbertBasis ℕ ℂ LineH) :
    (Submodule.span ℂ (Set.range (fun n : ℕ × ℕ => Cube.separatedInput (e n.1) (f n.2))))ᗮ=⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  apply (Signed.plane_tight (basis_tight e) (basis_tight f)).ext_zero
  intro n
  apply inner_eq_zero_symm.mp
  exact (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨n,rfl⟩)

def pairBasis (e f : HilbertBasis ℕ ℂ LineH) : HilbertBasis (ℕ × ℕ) ℂ PlaneH :=
  HilbertBasis.mkOfOrthogonalEqBot (pair_orthonormal e f) (pair_total e f)

@[simp] theorem pairBasis_apply (e f : HilbertBasis ℕ ℂ LineH) (n : ℕ × ℕ) :
    pairBasis e f n=Cube.separatedInput (e n.1) (f n.2) := by
  simp only [pairBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]

def shiftedBasis {a : ℂ} (ha : 0<a.re) (c d : ℂ) : HilbertBasis (ℕ × ℕ) ℂ PlaneH :=
  pairBasis (shifted ha c) (shifted ha d)

def basisCut (N : ℕ) : Finset (ℕ × ℕ) := (range N).image Nat.pairEquiv.symm
def basisPartial (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (N : ℕ) (g : PlaneH) : PlaneH :=
  ∑ n ∈ basisCut N,b.repr g n • b n

theorem basisPartial_range (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (N : ℕ) (g : PlaneH) :
    basisPartial b N g=∑ k ∈ range N,b.repr g (Nat.pairEquiv.symm k) • b (Nat.pairEquiv.symm k) := by
  unfold basisPartial basisCut
  rw [sum_image (fun i _ j _ h => Nat.pairEquiv.symm.injective h)]

theorem basis_partial_tendsto (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    Tendsto (fun N => basisPartial b N g) atTop (𝓝 g) := by
  simpa only [basisPartial_range,Function.comp_def] using
    (Nat.pairEquiv.symm.hasSum_iff.mpr (b.hasSum_repr g)).tendsto_sum_nat

theorem basis_partial_norm (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (N : ℕ) (g : PlaneH) :
    ‖basisPartial b N g‖^2=∑ n ∈ basisCut N,‖b.repr g n‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  unfold basisPartial
  rw [b.orthonormal.inner_sum]
  change (∑ n ∈ basisCut N,conj (b.repr g n)*b.repr g n).re=_
  simp only [Complex.conj_mul',Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]

theorem basis_partial_bound (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (N : ℕ) (g : PlaneH) :
    ‖basisPartial b N g‖≤‖g‖ := by
  have hb := b.orthonormal.sum_inner_products_le g (s:=basisCut N)
  have he : ‖basisPartial b N g‖^2≤‖g‖^2 := by
    rw [basis_partial_norm]
    simpa only [HilbertBasis.repr_apply_apply] using hb
  nlinarith [norm_nonneg (basisPartial b N g),norm_nonneg g]

theorem basis_mass_tendsto (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    Tendsto (fun N => ∑ n ∈ basisCut N,‖b.repr g n‖^2) atTop (𝓝 (‖g‖^2)) := by
  simpa only [basis_partial_norm] using (basis_partial_tendsto b g).norm.pow 2

end Strichartz.SpectralNextPlaneLimit
