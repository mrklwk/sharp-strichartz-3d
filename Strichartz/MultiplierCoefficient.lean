module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The odd multiplier and its scalar coefficient bound, independent of
any replacement estimate. These definitions and proofs are relocated
unchanged from ReplaceCore and MultiplierSquare. -/
noncomputable section
namespace Strichartz.Schmidt.Replace

def A : ℝ := 74841/100000
def B : ℝ := 30930/100000
def E : ℝ := 57659/100000

/-- The coefficient used for the odd part of the line multiplier. -/
def kappa : ℝ := (5/3:ℝ)^(3/2:ℝ)*(2:ℝ)^(-(2/3:ℝ))
def oddMultiplier (v : ℝ) := 4*kappa^3*v^3/(27*E^2)

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity

theorem kappa_cube : kappa^3 = (5/3:ℝ)^(9/2:ℝ)/4 := by
  unfold kappa
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/3),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Real.rpow_neg]
  ring

/-- A tighter cubic majorant leaves a uniform positive denominator. -/
theorem odd_cubic {v : ℝ} (hv : 0 ≤ v) : oddMultiplier v ≤ 111/100*v^3 := by
  have hk : 4*kappa^3/(27*E^2) ≤ 111/100 := by
    rw [kappa_cube]
    apply (div_le_iff₀ (by norm_num [E] : 0 < 27*E^2)).mpr
    have hpower : (5/3:ℝ)^(9/2:ℝ) ≤ (111/100)*(27*E^2) := by
      apply (sq_le_sq₀ (by positivity) (by norm_num [E])).mp
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/3)]
      norm_num [E]
    nlinarith only [hpower]
  unfold oddMultiplier
  calc
    _ = (4*kappa^3/(27*E^2))*v^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (pow_nonneg hv 3)

end Strichartz.Schmidt.Replace
