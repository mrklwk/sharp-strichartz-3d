module

public import Strichartz.FourthNorm
import all Strichartz.FourthNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Fourth
open Tensor PolynomialTest
variable (S : Finset R3) (z : R3 → ℂ)
variable (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
include hr hi

theorem form : 40000*PolynomialTest.cubic S z 4 = (⟪W S z,V S z⟫_ℂ).re := by
  have h₀ : ∑ u ∈ S, z u = 0 := by
    apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,hr.zero,hi.zero,
      Complex.zero_re,Complex.zero_im]
  have h₁ : ∀ x : R3, ∑ u ∈ S, z u * ↑⟪u,x⟫_ℝ = 0 := by
    intro x
    apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,hr.first,hi.first,
      Complex.zero_re,Complex.zero_im]
  have h₂ : ∑ u ∈ S, z u * (↑‖u‖:ℂ)^2 = 0 := by
    simp only [← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,hr.radial,hi.radial,
      Complex.zero_re,Complex.zero_im]
  have hl : PolynomialTest.cubic S z 4 = ∑ r ∈ S, (conj (z r)*Cubic.row S z r 4).re := by
    rw [PolynomialTest.cubic,sum_range_succ]
    suffices (∑ n ∈ range 4, ∑ r ∈ S, (conj (z r)*Cubic.row S z r n).re) = 0 by
      rw [this,zero_add]
    exact sum_eq_zero fun n hn => sum_eq_zero fun r _ => by
      rw [Cubic.row_low h₀ h₁ _ (mem_range.mp hn),mul_zero,Complex.zero_re]
  rw [hl,W,V]
  simp only [sum_inner]
  simp only [inner_sum,Cubic.row_four h₀ h₁ h₂]
  simp only [inner_smul_left,inner_smul_right,eip,oi,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem cauchy :
    (40000*PolynomialTest.cubic S z 4)^2 ≤ 17496*384*degreeMass S z 4 * (8*degreeMass S z 2)^2 := by
  rw [form S z hr hi,← sq_abs]
  have h := (Complex.abs_re_le_norm ⟪W S z,V S z⟫_ℂ).trans (norm_inner_le_norm ..)
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_pow,v_norm,u_norm]
  exact mul_le_mul_of_nonneg_right (w_le S z) (sq_nonneg _)

end Strichartz.Free.Gauss.Fourth
