module

public import Strichartz.SmoothEuclidean
import all Strichartz.SmoothEuclidean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Passing a polynomial Gaussian test to physical spacetime

The comparison is homogeneous, so no oscillator normalization is needed.
The complex argument at a spacetime point is c Uf / Ug minus one.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational

variable {a b z : ℂ} {c s : ℝ}

theorem test_power (hc : 0 ≤ c) (he : c^2 = 1+s) :
    c^(4/3:ℝ) = (1+s)^(2/3:ℝ) := by
  rw [← he,← Real.rpow_natCast_mul hc]
  norm_num

theorem density_scaled (hc : 0 ≤ c) (he : c^2 = 1+s)
    (hz : (1+z)*b = (c:ℂ)*a) :
    density b * ‖1+z‖^(10/3:ℝ) = (1+s)*(1+s)^(2/3:ℝ)*density a := by
  unfold density
  rw [mul_comm,← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),← norm_mul,hz,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Real.mul_rpow hc (norm_nonneg _)]
  have h : c^(10/3:ℝ) = (1+s)*(1+s)^(2/3:ℝ) := by
    rw [← test_power hc he,← he,mul_comm (c^2),← Real.rpow_add_natCast' hc (by norm_num : (4/3:ℝ)+↑(2:ℕ) ≠ 0)]
    norm_num
  rw [h]

theorem scale_pairing (hc : 0 ≤ c) (he : c^2 = 1+s)
    (hz : (1+z)*b = (c:ℂ)*a) :
    (1+s)^(2/3:ℝ)*c*(‖a‖^(4/3:ℝ)*(star a*b).re) =
      density b * ((1+z).re * ‖1+z‖^(4/3:ℝ)) := by
  have hn : ‖1+z‖^(4/3:ℝ)*‖b‖^(4/3:ℝ) = (1+s)^(2/3:ℝ)*‖a‖^(4/3:ℝ) := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),← norm_mul,hz,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Real.mul_rpow hc (norm_nonneg _),
      test_power hc he]
  have hr : (1+z).re * ‖b‖^2 = c * (star a*b).re := by
    have hp := congrArg (fun x : ℂ => (star x * b).re) hz
    rw [star_mul',star_mul',mul_assoc,mul_assoc,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow] at hp
    simpa only [Complex.star_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,neg_zero,zero_mul,mul_zero,sub_zero] using hp
  have hb : density b = ‖b‖^(4/3:ℝ)*‖b‖^2 := by
    rw [← Real.rpow_add_natCast' (norm_nonneg b) (by norm_num : (4/3:ℝ) + ↑(2:ℕ) ≠ 0),
      show (4/3:ℝ) + ↑(2:ℕ) = 10/3 by norm_num]
    rfl
  rw [hb]
  linear_combination -(c * (star a*b).re) * hn - (‖1+z‖^(4/3:ℝ)*‖b‖^(4/3:ℝ)) * hr

abbrev Domain := ℝ × Lens.Space

def rel (f g : H) (c : ℝ) (p : Domain) : ℂ := (c:ℂ)*U f p / U g p - 1

theorem measurable_rel (f g : H) (c : ℝ) : Measurable (rel f g c) :=
  ((measurable_const.mul (measurable_U f)).div (measurable_U g)).sub measurable_const

theorem rel_eq {f g : H} (c : ℝ) {p : Domain} (hg : U g p ≠ 0) :
    (1+rel f g c p)*U g p = (c:ℂ)*U f p := by
  rw [rel,add_sub_cancel,div_mul_cancel₀ _ hg]

end Strichartz.Free.Gauss
