module

public import Strichartz.GroundBilinearPhase29
import all Strichartz.GroundBilinearPhase29
public import Strichartz.GroundBilinearContinuityLimit29
import all Strichartz.GroundBilinearContinuityLimit29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Both physical complex-square cancellations for arbitrary L2 input
with low Cartesian Hermite modes absent. No finite-support hypothesis remains. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit
open SpectralNextIdentificationTwo

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem source_square_cancellations_repr (g : PlaneH)
    (hzero : ∀ n : ℕ × ℕ,pairDegree n<3 → (shiftedBasis ha c d).repr g n=0) :
    (∫ t,sourceSquare ha c d g t ∂timeLaw ha)=0 ∧
    (∫ t,((sourceSquare ha c d g t)^2).re ∂timeLaw ha)=0 := by
  apply source_square_cancellations_of_approx ha c d
    (fun N => basisPartial (shiftedBasis ha c d) N g) g
    (basis_partial_tendsto (shiftedBasis ha c d) g) ‖g‖ (norm_nonneg g)
    (fun N => basis_partial_bound (shiftedBasis ha c d) N g)
  · intro N
    exact source_square_finite_mean_zero ha c d (basisCut N) ((shiftedBasis ha c d).repr g) hzero
  · intro N
    exact source_square_finite_square_mean_zero ha c d (basisCut N) ((shiftedBasis ha c d).repr g) hzero

theorem source_square_cancellations_low (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0) :
    (∫ t,sourceSquare ha c d g t ∂timeLaw ha)=0 ∧
    (∫ t,((sourceSquare ha c d g t)^2).re ∂timeLaw ha)=0 := by
  apply source_square_cancellations_repr ha c d g
  intro n hn
  rw [HilbertBasis.repr_apply_apply]
  exact inner_eq_zero_symm.mpr (hzero n.1 n.2 hn)

end Strichartz.LineVariation.GaussianRatio
