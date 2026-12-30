module

public import Strichartz.PacketNormal
import all Strichartz.PacketNormal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Frame
open PacketCancel

theorem beta_inv (b : ℝ) : (beta b)⁻¹ = 1 + ↑(2*b)*Complex.I := by
  rw [beta,inv_div,width]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem scale_var (b : ℝ) :
    (↑(scale b):ℂ)^2 * (PacketCancel.beta b - 1/2) = (PacketCancel.beta b)^2 := by
  have h : (beta b)⁻¹ + (conj (beta b))⁻¹ = 2 := by
    rw [← map_inv₀,beta_inv]
    simp only [map_one,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hn := beta_ne b
  have hc : conj (beta b) ≠ 0 := by simpa using hn
  field_simp at h
  rw [← Complex.ofReal_pow,scale,mul_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_mul,
    Complex.ofReal_pow,← Complex.mul_conj']
  push_cast
  linear_combination -beta b * h

theorem coeff_sq (b : ℝ) : ‖coeff b‖^2 = 1/2 := by
  have hp : 0 < ‖beta b‖ := norm_pos_iff.mpr (beta_ne b)
  rw [coeff,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by unfold scale; positivity),
    norm_mul,Complex.norm_ofNat,scale,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  field_simp

end Strichartz.Free.Gauss.Frame
