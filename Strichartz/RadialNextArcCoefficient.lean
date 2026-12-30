module

public import Strichartz.ArcRemaining
import all Strichartz.ArcRemaining
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Fourier coefficients of the symmetric time arc used in the
radial test. The formula includes the ground mode and every tail mode. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.ArcBounds
set_option maxHeartbeats 900000

def arcCoefficient (φ : ℝ) (n : ℕ) : ℂ :=
  (∫ θ in -φ..φ, Complex.exp (-(n:ℂ)*Complex.I*(θ:ℂ)))/(↑(2*Real.pi):ℂ)

theorem arcCoefficient_zero (φ : ℝ) : arcCoefficient φ 0=(φ/Real.pi:ℝ) := by
  simp only [arcCoefficient,Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const]
  erw [Complex.real_smul]
  rw [mul_one]
  push_cast
  field_simp
  ring

theorem arcCoefficient_pos (φ : ℝ) {n : ℕ} (hn : 0<n) :
    arcCoefficient φ n=(Real.sin ((n:ℝ)*φ)/((n:ℝ)*Real.pi):ℝ) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hc : -(n:ℂ)*Complex.I≠0 := mul_ne_zero (neg_ne_zero.mpr hnC) Complex.I_ne_zero
  have he (t:ℝ) : -(n:ℂ)*Complex.I*(t:ℂ)=((-(n:ℝ)*t:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [arcCoefficient,integral_exp_mul_complex hc,he,he]
  simp only [Complex.exp_mul_I,Complex.ofReal_neg,Complex.ofReal_mul]
  push_cast
  field_simp
  simp only [Complex.cos_neg,Complex.sin_neg]
  ring

theorem arcCoefficient_eq (φ : ℝ) (n : ℕ) :
    arcCoefficient φ n=if n=0 then (φ/Real.pi:ℝ) else
      (Real.sin ((n:ℝ)*φ)/((n:ℝ)*Real.pi):ℝ) := by
  by_cases h:n=0
  · subst n; simpa using arcCoefficient_zero φ
  · rw [if_neg h]
    exact arcCoefficient_pos φ (Nat.pos_of_ne_zero h)

theorem arcCoefficient_real (φ : ℝ) (n : ℕ) : (arcCoefficient φ n).im=0 := by
  rw [arcCoefficient_eq]
  split <;> exact Complex.ofReal_im _

theorem arcCoefficient_bound (φ : ℝ) {n : ℕ} (hn : 0<n) :
    ‖arcCoefficient φ n‖≤1/((n:ℝ)*Real.pi) := by
  rw [arcCoefficient_pos φ hn,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (mul_pos (by exact_mod_cast hn) Real.pi_pos)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

end Strichartz.ArcBounds
