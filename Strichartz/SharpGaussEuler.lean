module

public import Strichartz.SmoothEuclidean
import all Strichartz.SmoothEuclidean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Euler error in a normalized Gaussian direction

The overlap constraint makes the difference of the rescaled test and the
unit input orthogonal to the input. Only this difference contributes to
the error in the supporting functional.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Variational
open Lens SmoothMax

theorem gauss_dist {f g : H} {c : ℝ} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hip : c * ⟪f,g⟫_ℝ = 1) : ‖c • g - f‖^2 = c^2-1 := by
  rw [norm_sub_sq_real,real_inner_comm,real_inner_smul_right,hip,hf,norm_smul,hg,
    mul_one,Real.norm_eq_abs,sq_abs]
  ring

private theorem pairing_density (a : ℂ) :
    ‖a‖^(4/3:ℝ) * (star a * a).re = density a := by
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
    ← Real.rpow_add_natCast' (norm_nonneg a) (by norm_num : (4/3:ℝ) + ↑(2:ℕ) ≠ 0),
    show (4/3:ℝ) + ↑(2:ℕ) = 10/3 by norm_num]
  rfl

theorem pairing_difference (f g : H) (c : ℝ) :
    pairing f (c • g - f) = c * pairing f g - J f := by
  have hu := linear_U c (-1) g f
  simp only [neg_one_smul,← sub_eq_add_neg] at hu
  unfold pairing J mass
  erw [← integral_const_mul,← integral_sub ((pairing_integrable f g).const_mul c) (finite f)]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  rw [hz,mul_sub (star (U f z)),mul_smul_comm,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,mul_sub (‖U f z‖^(4/3:ℝ)),pairing_density,mul_left_comm]

theorem euler_gaussian {f g : H} {c : ℝ} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hip : c * ⟪f,g⟫_ℝ = 1) :
    J f - Real.sqrt (2 * SmoothMax.value J * (SmoothMax.value J - J f)) *
      Real.sqrt (c^2-1) ≤ c * pairing f g := by
  have ht : ⟪f,c • g - f⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,hip,real_inner_self_eq_norm_sq,hf,one_pow,sub_self]
  have h := euler_deficit hf (c • g - f)
  rw [ht,mul_zero,sub_zero,pairing_difference,gauss_dist hf hg hip] at h
  have hp : 0 ≤ 2 * value J * (value J - J f) :=
    mul_nonneg (mul_nonneg (by norm_num) law.value_pos.le) (sub_nonneg.mpr (law.le_value hf))
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hp] at hs
  linarith only [(neg_le_abs _).trans hs]

end Strichartz.Free.Variational
