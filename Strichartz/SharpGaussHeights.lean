module

public import Strichartz.Packet
import all Strichartz.Packet

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The physical and Fourier heights of a Gaussian -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {c : ℂ} (hc : ‖c‖ = 1)

include ha hc in
theorem height :
    ∀ᵐ x ∂volume, ‖wave ha b p q c x‖^4 =
      (π^(-3/4:ℝ))^4 * (a^2/(1+4*b^2))^3 *
        exp (-(2*‖a • x+q‖^2/(1+4*b^2))) := by
  have he := (measurePreserving_add_right volume q).quasiMeasurePreserving.ae
    (gaussian_flow_norm b)
  filter_upwards [wave_ae ha b p q c,(Measure.quasiMeasurePreserving_smul volume ha.ne').ae he]
    with x hx hx'
  rw [hx,move_norm ha p q hc,hx',mul_pow,mul_pow,mul_pow,
    ← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+4*b^2),
    show (3/2:ℝ)*(↑(4:ℕ)) = (↑(6:ℕ)) by norm_num,Real.rpow_natCast,
    show (-3/4:ℝ)*(↑(4:ℕ)) = -(↑(3:ℕ)) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,← Real.exp_natCast_mul,
    show ↑(4:ℕ) * (-‖a • x+q‖^2 / (2*(1+4*b^2))) = -(2*‖a • x+q‖^2/(1+4*b^2)) by field_simp; ring]
  rw [div_pow,div_eq_mul_inv]
  ring

include ha hc in
theorem freq_norm (ξ : R3) :
    ‖freqMove a p q c (baseFreq b) ξ‖ =
      a^(3/2:ℝ)/a^3 * (‖factor‖ * exp (-(2*π^2*‖ξ-p‖^2/a^2))) := by
  rw [freqMove,norm_mul,norm_mul,norm_div,norm_mul,hc,one_mul,carrier_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_real,
    Real.norm_of_nonneg (by positivity),baseFreq,norm_mul,packet,Complex.norm_exp,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.neg_re,norm_smul,Real.norm_of_nonneg (by positivity)]
  simp only [width,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.one_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  congr 3
  ring

include ha hc in
theorem freq_height :
    ∀ᵐ ξ ∂volume, ‖fourier (wave ha b p q c) ξ‖^4 =
      ‖factor‖^4 * (1/a^2)^3 * exp (-(8*π^2*‖ξ-p‖^2/a^2)) := by
  filter_upwards [wave_fourier ha b p q c] with ξ hξ
  rw [hξ,freq_norm ha b p q hc,mul_pow,mul_pow,div_pow,
    ← Real.rpow_mul_natCast ha.le,
    show (3/2:ℝ)*(↑(4:ℕ)) = (↑(6:ℕ)) by norm_num,Real.rpow_natCast,
    ← Real.exp_natCast_mul,
    show ↑(4:ℕ) * (-(2*π^2*‖ξ-p‖^2/a^2)) = -(8*π^2*‖ξ-p‖^2/a^2) by ring]
  field_simp

end Strichartz.Free.Gauss
