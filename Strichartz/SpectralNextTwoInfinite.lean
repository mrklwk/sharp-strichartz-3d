module

public import Strichartz.SpectralNextTwoTransport
import all Strichartz.SpectralNextTwoTransport

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact mean bound for arbitrary L² planar inputs with the
specified shifted-Hermite support, including the full even-mode mass. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis ProductL2
open SpectralNextIdentificationTwo

def evenMass (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) : ℝ :=
  ∑' n : ℕ × ℕ,if pairDegree n%2=0 then ‖b.repr g n‖^2 else 0

theorem coefficient_square_summable (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    Summable (fun n => ‖b.repr g n‖^2) := by
  simpa only [HilbertBasis.repr_apply_apply] using b.orthonormal.inner_products_summable g

theorem even_square_summable (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    Summable (fun n => if pairDegree n%2=0 then ‖b.repr g n‖^2 else 0) := by
  apply Summable.of_nonneg_of_le _ _ (coefficient_square_summable b g)
  · intro n; split_ifs <;> positivity
  · intro n; split_ifs <;> simp only [le_refl,sq_nonneg]

theorem basis_sum_tendsto (h : (ℕ × ℕ) → ℝ) (L : ℝ) (hs : HasSum h L) :
    Tendsto (fun N => ∑ n ∈ basisCut N,h n) atTop (𝓝 L) := by
  have he (N : ℕ) : (∑ n ∈ basisCut N,h n)=∑ k ∈ range N,h (Nat.pairEquiv.symm k) := by
    unfold basisCut
    rw [sum_image (fun i _ j _ hij => Nat.pairEquiv.symm.injective hij)]
  simp only [he]
  exact (Nat.pairEquiv.symm.hasSum_iff.mpr hs).tendsto_sum_nat

theorem even_mass_tendsto (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    Tendsto (fun N => ∑ n ∈ (basisCut N).filter (fun n => pairDegree n%2=0),‖b.repr g n‖^2)
      atTop (𝓝 (evenMass b g)) := by
  simp only [sum_filter]
  exact basis_sum_tendsto _ _ (even_square_summable b g).hasSum

theorem moving_mean_supported {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hhigh : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 → 3≤pairDegree n)
    (haxis : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 →
      pairDegree n≤4 → n.1=0 ∨ n.2=0) :
    movingMean a c d g≤(9/25:ℝ)*‖g‖^2-(19/500:ℝ)*evenMass (shiftedBasis ha c d) g := by
  let b := shiftedBasis ha c d
  have hl := moving_mean_tendsto ha c d (fun N => basisPartial b N g) g
    (basis_partial_tendsto b g) ‖g‖ (norm_nonneg _) (fun N => basis_partial_bound b N g)
  have hr := ((basis_mass_tendsto b g).const_mul (9/25:ℝ)).sub
    ((even_mass_tendsto b g).const_mul (19/500:ℝ))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with N
  change movingMean a c d (finiteInput ha c d (basisCut N) (b.repr g))≤_
  rw [moving_mean_finite]
  exact normalized_moment_supported_coefficients (basisCut N) (b.repr g)
    (fun n _ => hhigh n) (fun n _ => haxis n) ha

theorem moving_gaussian_mean_supported {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hhigh : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 → 3≤pairDegree n)
    (haxis : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 →
      pairDegree n≤4 → n.1=0 ∨ n.2=0) :
    (5/3:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Lens.Plane,movingValue a c d t x*‖planeRep g (t,x)‖^2))≤
        (9/25:ℝ)*‖g‖^2-(19/500:ℝ)*evenMass (shiftedBasis ha c d) g := by
  rw [←moving_mean_integral]
  exact moving_mean_supported ha c d g hhigh haxis

end Strichartz.SpectralNextPlaneLimit
