module

public import Strichartz.DualCut
import all Strichartz.DualCut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalization and dual pairing for a truncated input -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.DualCut
open Lens
variable {u : Z → ℂ} {R c : ℝ}

theorem norming (u : Z → ℂ) (hR : 0 < R) (hc : 0 < c) :
    (∫ z, ‖test u R c z‖^(10/7:ℝ)) = c^(10/7:ℝ) * ∫ z, weight u R z := by
  refine Eq.trans ?_ (integral_const_mul (μ := volume) (c^(10/7:ℝ)) (weight u R))
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ region u R
  · rw [test_norm hR hc hz,Real.mul_rpow hc.le (by positivity),
      ← Real.rpow_mul (norm_nonneg _),show (7/3:ℝ)*(10/7)=10/3 by norm_num,
      weight,Set.indicator_of_mem hz,density]
  · simp only [test,weight,Set.indicator_of_notMem hz,norm_zero,
      Real.zero_rpow (by norm_num : (10/7:ℝ) ≠ 0),mul_zero]

theorem pairing (u : Z → ℂ) (R c : ℝ) :
    (∫ z, star (test u R c z) * u z) = ↑(c * ∫ z, weight u R z) := by
  rw [← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ region u R
  · have hp : ‖u z‖^(4/3:ℝ) * ‖u z‖^2 = ‖u z‖^(10/3:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
        show (4/3:ℝ)+(↑(2:ℕ):ℝ) = 10/3 by norm_num]
    simp only [test,weight,Set.indicator_of_mem hz,Complex.star_def,map_mul,
      Complex.conj_ofReal,mul_assoc,Complex.conj_mul',density,← hp]
    push_cast
    ring
  · simp [test,weight,hz]

theorem normalize {M : ℝ} (h : 0 < M) :
    (M^(-(7/10):ℝ))^(10/7:ℝ) * M = 1 := by
  rw [← Real.rpow_mul h.le,show (-(7/10):ℝ)*(10/7)= -1 by norm_num,
    Real.rpow_neg_one,inv_mul_cancel₀ h.ne']

theorem recover {M A : ℝ} (h : 0 < M) (_hA : 0 ≤ A) (he : M^(-(7/10):ℝ) * M ≤ A) :
    M ≤ A^(10/3:ℝ) := by
  have e : M^(-(7/10):ℝ) * M = M^(3/10:ℝ) := by
    rw [show (3/10:ℝ)= -(7/10)+1 by norm_num,Real.rpow_add h,Real.rpow_one]
  rw [e] at he
  have ht := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 10/3)
  rwa [← Real.rpow_mul h.le,show (3/10:ℝ)*(10/3)=1 by norm_num,Real.rpow_one] at ht

end Strichartz.Free.DualCut
