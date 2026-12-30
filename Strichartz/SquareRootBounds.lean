module

public import Strichartz.GaussianMoments
import all Strichartz.GaussianMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer certificates for the exact square roots in Gaussian moments. -/
namespace Strichartz.GaussianMoments
open Real

theorem sqrt_ratio_bounds (p q r s : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hl : r^2*q ≤ p*s^2) (hu : p*s^2 ≤ (r+1)^2*q) :
    (r:ℝ)/s ≤ √((p:ℝ)/q) ∧ √((p:ℝ)/q) ≤ (r+1:ℕ)/s := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  constructor
  · apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [div_pow,sq_sqrt (by positivity)]
    apply (div_le_div_iff₀ (by positivity) hq').mpr
    exact_mod_cast hl
  · apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [div_pow,sq_sqrt (by positivity)]
    apply (div_le_div_iff₀ hq' (by positivity)).mpr
    exact_mod_cast hu

end Strichartz.GaussianMoments
