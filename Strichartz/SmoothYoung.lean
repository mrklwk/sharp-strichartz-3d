module

public import Strichartz.Quad
import all Strichartz.Quad
public import Strichartz.SmoothDichotomy
import all Strichartz.SmoothDichotomy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The weighted arithmetic-geometric mean estimate in free coordinates -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens Variational SmoothMax

theorem gaussian_coefficient :
    1 ≤ (112867/100000:ℝ)^3 * (32*√3) * (value J)^3 := by
  have hg := constant_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg.le gaussian_le_value 3) (by positivity))
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul constant]
  unfold constant
  rw [show (3:ℕ)*2 = 6 from rfl, mul_pow (1/2:ℝ), ← Real.rpow_mul_natCast
    (by norm_num : (0:ℝ) ≤ 3/5),show (3/2:ℝ)*↑(6:ℕ) = ↑(9:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

theorem free_young (p v : ℂ) :
    ‖p*v‖^(4/3:ℝ) ≤ value J * (112867/300000) *
        (2*(4*‖p‖^2) + (2*√3)*‖v‖^4) := by
  have hk := law.value_pos
  rw [mul_assoc,← div_le_iff₀' hk]
  apply Schmidt.quad_weight (by positivity) (by positivity)
  rw [div_pow,← Real.rpow_mul_natCast (norm_nonneg _),
    show (4/3:ℝ)*↑(3:ℕ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    norm_mul,mul_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right gaussian_coefficient
    (by positivity : 0 ≤ ‖p‖^4*‖v‖^4)]

/-- The weights may depend on different spatial coordinates. -/
theorem quadratic_from_moments {G W : H} {X Y : ℝ × Lens.Space → ℝ} {a b : ℝ}
    (hp : ∀ᵐ z ∂volume, ‖U G z‖^(4/3:ℝ) ≤ value J * (112867/300000) * (2*X z + Y z))
    (ix : Integrable (fun z => X z * ‖U W z‖^2))
    (iy : Integrable (fun z => Y z * ‖U W z‖^2))
    (hx : (∫ z, X z * ‖U W z‖^2) ≤ a) (hy : (∫ z, Y z * ‖U W z‖^2) ≤ b) :
    (∫ z, ‖U G z‖^(4/3:ℝ) * ‖U W z‖^2) ≤ value J * (112867/300000) * (2*a+b) := by
  have hi := mixed_integrable (v := U G) (w := U W) (finite _) (finite _)
  have hb := (((ix.const_mul 2).add iy).const_mul (value J * (112867/300000)))
  simp only [Pi.add_apply] at hb
  refine (integral_mono_ae hi hb ?_).trans ?_
  · filter_upwards [hp] with z hz
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hz (sq_nonneg ‖U W z‖)
  rw [integral_const_mul,integral_add (ix.const_mul 2) iy,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,hy])
    (mul_nonneg law.value_pos.le (by norm_num))

end Strichartz.Free
