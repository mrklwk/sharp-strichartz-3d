module

public import Strichartz.TwoRowsStability41
import all Strichartz.TwoRowsStability41
public import Strichartz.SharpConstantAfterRadial30
import all Strichartz.SharpConstantAfterRadial30

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact three-dimensional sharp constant from planar rows 0 and 10.
Rows 1 through 9 are absent from the hypotheses. -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Gauss

private theorem compact_from_two_rows41
    (h₀q : (Stability.Hermite.row 0).Tiny)
    (h₀m : (Stability.Hermite.row 0).Matrices)
    (h₁q : (Stability.Hermite.row 10).Tiny)
    (h₁m : (Stability.Hermite.row 10).Matrices) : Gauss.CompactOverlap := by
  have h := Stability.Hermite.no_exception_from_two_rows41 h₀q h₀m h₁q h₁m
  exact compact_after_six h
    (Gauss.refined_after_projections h Gauss.variation_estimates Gauss.multiplier_bound
      (Gauss.time_bounds_of_radial
        Stability.SixProbe.RadialEndpoint30.CompleteCells.radial_time_bounds))

theorem sharp_constant_from_two_rows41
    (h₀q : (Stability.Hermite.row 0).Tiny)
    (h₀m : (Stability.Hermite.row 0).Matrices)
    (h₁q : (Stability.Hermite.row 10).Tiny)
    (h₁m : (Stability.Hermite.row 10).Matrices) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_overlap (compact_from_two_rows41 h₀q h₀m h₁q h₁m)

theorem sharp_estimate_from_two_rows41
    (h₀q : (Stability.Hermite.row 0).Tiny)
    (h₀m : (Stability.Hermite.row 0).Matrices)
    (h₁q : (Stability.Hermite.row 10).Tiny)
    (h₁m : (Stability.Hermite.row 10).Matrices)
    {f : H} {u : ℝ × R3 → ℂ} (hu : Measurable u)
    (hs : ∀ᵐ t ∂volume,(fun x => u (t,x))=ᵐ[volume] ⇑(flow t f)) :
    eLpNorm u (ENNReal.ofReal (10/3:ℝ)) volume ≤
      ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)*‖f‖) :=
  sharp_estimate_of_polynomials polynomial_tests
    (compact_from_two_rows41 h₀q h₀m h₁q h₁m) hu hs

#print axioms sharp_constant_from_two_rows41
#print axioms sharp_estimate_from_two_rows41
end Strichartz.Free
