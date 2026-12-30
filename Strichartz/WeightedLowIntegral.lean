module

public import Strichartz.WeightedLowBounds
import all Strichartz.WeightedLowBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The certified tensor entries are products of genuine planar Laguerre
Gram integrals at Gaussian scale 3/5. -/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Strichartz.Projection.Schur.WeightedLow
open Strichartz.Free.Gauss.Spectrum

theorem integral_mode_three_fifths (l i j : ℕ) :
    (∫ x, Planar.mode l i ((3/5)*x) * Planar.mode l j ((3/5)*x) ∂Planar.law) =
      V (2/5) l i j := by
  convert Planar.integral_mode (p := 2/5) (by norm_num) l i j using 1; norm_num

theorem tensor_eq_integrals (H l i j : ℕ) :
    tensor H l i j =
      (∫ x, Planar.mode l i ((3/5)*x) * Planar.mode l j ((3/5)*x) ∂Planar.law) *
      (∫ x, Planar.mode l (H-i) ((3/5)*x) * Planar.mode l (H-j) ((3/5)*x) ∂Planar.law) := by
  rw [integral_mode_three_fifths,integral_mode_three_fifths]
  rfl

theorem integral_gram_bound {H l : ℕ} (h : 2*H+2*l ≤ 20) (a : ℕ → ℂ) :
    (∑ i ∈ indices H l, ∑ j ∈ indices H l,
      ((∫ x, Planar.mode l i ((3/5)*x) * Planar.mode l j ((3/5)*x) ∂Planar.law) *
       (∫ x, Planar.mode l (H-i) ((3/5)*x) * Planar.mode l (H-j) ((3/5)*x) ∂Planar.law)) *
        (conj (a i)*a j).re) ≤ 29/100 * ∑ i ∈ indices H l, ‖a i‖^2 := by
  simpa only [←tensor_eq_integrals,tensorForm] using quadratic_bound_total_degree h a

end Strichartz.Projection.Schur.WeightedLow
