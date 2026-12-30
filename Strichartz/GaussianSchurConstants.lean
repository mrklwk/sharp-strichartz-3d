module

public import Strichartz.GaussianSchurTreeData
import all Strichartz.GaussianSchurTreeData
public import Strichartz.MultiplierCoefficient
import all Strichartz.MultiplierCoefficient

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact enclosures of the two algebraic constants used in the
compact Schur certificate. -/
noncomputable section
open Real
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

theorem kappa_sixth : kappa^6 = (5:ℝ)^9/(16*3^9) := by
  rw [show (6:ℕ)=3*2 by decide,pow_mul,kappa_cube,div_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/3)]
  norm_num

theorem kappa_bounds :
    (kappaFloor:ℝ)/constantScale ≤ kappa ∧
      kappa ≤ ((kappaFloor+1:ℕ):ℝ)/constantScale := by
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) kappa_pos.le (by decide : (6:ℕ) ≠ 0)).mp
    rw [div_pow,kappa_sixth]
    norm_num [kappaFloor,constantScale]
  · apply (pow_le_pow_iff_left₀ kappa_pos.le (by positivity) (by decide : (6:ℕ) ≠ 0)).mp
    rw [div_pow,kappa_sixth]
    norm_num [kappaFloor,constantScale]

theorem sqrt_three_fifths_bounds :
    (sqrtFloor:ℝ)/constantScale ≤ √(3/5:ℝ) ∧
      √(3/5:ℝ) ≤ ((sqrtFloor+1:ℕ):ℝ)/constantScale := by
  exact sqrt_ratio_bounds 3 5 sqrtFloor constantScale (by decide)
    (by norm_num [constantScale])
    (by norm_num [sqrtFloor,constantScale]) (by norm_num [sqrtFloor,constantScale])

end Strichartz.GaussianMoments.SchurTree
