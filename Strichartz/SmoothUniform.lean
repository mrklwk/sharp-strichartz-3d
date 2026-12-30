module

public import Strichartz.SmoothAngle
import all Strichartz.SmoothAngle
public import Strichartz.SmoothMargin
import all Strichartz.SmoothMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Transfer of a cubic estimate to every free solution in three dimensions -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Variational
open Lens SmoothMax

theorem osc_to_free (g : H) : π*oscValue g = 2*J g := by
  have hc : 0 < (3/5:ℝ)^(3/2:ℝ) := by positivity
  unfold oscValue Space.gaussDen constant J
  field_simp

theorem above_gaussian {g : H} (hg : constant ≤ J g) :
    1391/2000 < 4*√3*(π*oscValue g)^3 := by
  obtain ⟨hc,hq⟩ := angular_level hg
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/5)^3) hq 3
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hh]

theorem cubic_limit {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n))
    (h : ∀ n, 4*√3*(π*oscValue (A n (f n)))^3 ≤ 1) :
    32*√3*(value J)^3 ≤ 1 := by
  have ht := ((limits hm).1.pow 3).const_mul (32 * √3)
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have he := h n
  rw [osc_to_free] at he
  linarith only [he]

theorem norm_limit (h : 32*√3*(value J)^3 ≤ 1) (g : H) :
    ‖sol g‖ ≤ (1/(32*√3))^(1/10:ℝ) * ‖g‖ := by
  have hv : 0 < value J := law.value_pos
  have h1 : value J^3 ≤ 1/(32*√3) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h2 := Real.rpow_le_rpow (pow_nonneg hv.le 3) h1 (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul hv.le,show (↑(3:ℕ):ℝ)*(1/10) = 3/10 by norm_num] at h2
  rw [norm_sol]
  refine (Real.rpow_le_rpow (nonneg _) (law.bound g) (by norm_num : (0:ℝ) ≤ 3/10)).trans ?_
  rw [Real.mul_rpow (by positivity) hv.le,← Real.rpow_mul (norm_nonneg _),
    show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem compare_gaussian :
    (1/(32*√3))^(1/10:ℝ) < (1037/1000:ℝ)*constant^(3/10:ℝ) := by
  have hg := constant_pos
  apply lt_of_pow_lt_pow_left₀ 20 (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast hg.le]
  rw [show (1/10:ℝ)*↑(20:ℕ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast,
    show (3/10:ℝ)*↑(20:ℕ) = ↑(6:ℕ) by norm_num,Real.rpow_natCast]
  unfold constant
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),mul_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/2:ℝ)*↑(6:ℕ) = ↑(9:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

end Strichartz.Free.Variational
