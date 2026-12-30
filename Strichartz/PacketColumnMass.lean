module

public import Strichartz.PacketColumnSum
import all Strichartz.PacketColumnSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real Finset
namespace Strichartz.Free.Gauss.Frame

private theorem norm_sq_coeff (b : ℝ) (z : ℂ) (n : ℕ) :
    ‖coeff b^n*z‖^2 = (1/2:ℝ)^n*‖z‖^2 := by
  rw [norm_mul,norm_pow,mul_pow,← pow_mul,mul_comm n,pow_mul,coeff_sq]

theorem column_mass_bound (S : Finset R3) (d : R3 → ℂ) (b : ℝ)
    (F : R3 → R3) (D : R3 → ℂ)
    (hc : ∑ i, ‖∫ x, D x * (Phi F i x * Phi F none x)‖^2 ≤ 1)
    (hx : ∀ u : R3, (∫ x, D x * (X u (F x) * R (F x))) =
      coeff b^3 * vec S d u)
    (hz : (∫ x, D x * (R (F x) * R (F x))) =
      coeff b^4 * scalar S d) : columnMass S d ≤ 3/5 := by
  have ha (i : Ix) :
      ‖∫ x, D x * (Phi F (some i) x * Phi F none x)‖^2 =
        ‖vec S d (e i)‖^2 / 48 := by
    simp only [Phi,← mul_div_assoc]
    erw [integral_div,hx]
    rw [norm_div,div_pow,norm_sq_coeff,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Real.sq_sqrt (by norm_num)]
    ring
  have hb : ‖∫ x, D x * (Phi F none x * Phi F none x)‖^2 =
      ‖scalar S d‖^2 / 576 := by
    simp only [Phi,div_mul_div_comm]
    simp only [← mul_div_assoc]
    erw [integral_div,hz]
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6),
      norm_div,div_pow,norm_sq_coeff,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
    ring
  rw [Fintype.sum_option,hb] at hc
  simp only [ha,← sum_div] at hc
  unfold columnMass
  linarith only [hc]

end Strichartz.Free.Gauss.Frame
