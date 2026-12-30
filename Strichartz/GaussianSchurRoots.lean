module

public import Strichartz.GaussianSchurWeightDefs
import all Strichartz.GaussianSchurWeightDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem root_checks : (List.range 513).all rootCheck = true := by decide +kernel

theorem root_bounds (j : ℕ) (hj : j ≤ 512) :
    (rootValue j:ℝ)/Certificate.scale ≤ Real.sqrt (3/(3+2*(j:ℝ))) ∧
    Real.sqrt (3/(3+2*(j:ℝ))) ≤ ((rootValue j+1:ℕ):ℝ)/Certificate.scale := by
  have h := List.all_eq_true.mp root_checks j (List.mem_range.mpr (by omega))
  have hc : (rootValue j)^2*(3+2*j) ≤ 3*Certificate.scale^2 ∧
      3*Certificate.scale^2 ≤ (rootValue j+1)^2*(3+2*j) := of_decide_eq_true h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    sqrt_ratio_bounds 3 (3+2*j) (rootValue j) Certificate.scale
      (by omega) (by unfold Certificate.scale; positivity) hc.1 hc.2

end Strichartz.GaussianMoments.SchurTree
