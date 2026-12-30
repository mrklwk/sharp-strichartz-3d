module

public import Strichartz.FourBlockLocal
import all Strichartz.FourBlockLocal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Antipodal pure powers in a degree n circular coordinate block. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Polynomial Finset Real

theorem K_flip (n b j : ℕ) (hb : b ≤ n) (hj : j ≤ n) :
    K n b (n-j) = (-1:ℝ)^b * K n b j := by
  have h := congrArg (fun f : ℝ[X] => f.coeff j) (reflect_gen n b hb)
  simpa only [coeff_reflect,revAt_le hj,coeff_C_mul,K] using h

def amp (n b : ℕ) (x y : ℂ) :=
  (√((n.choose b:ℝ)/2^n):ℂ)*(x+(((-1:ℝ)^b):ℂ)*y)

theorem amp_sq (n b : ℕ) (x y : ℂ) :
    ‖amp n b x y‖^2 = (n.choose b:ℝ)/2^n *
      (‖x‖^2+‖y‖^2+(-1:ℝ)^b*(2*(x.re*y.re+x.im*y.im))) := by
  rw [amp,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity)]
  congr 1
  simp only [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.mul_im,zero_mul,add_zero,sub_zero]
  have he : ((-1:ℝ)^b)^2 = 1 := by rw [← pow_mul,Nat.mul_comm b 2,pow_mul]; norm_num
  linarith only [congrArg (fun z => z*(y.re^2+y.im^2)) he]

theorem moment (n j : ℕ) (hj : 2*j < n) (x y : ℂ) :
    ∑ b ∈ range (n+1), ‖amp n b x y‖^2*K n b j^2 =
      (‖x‖^2+‖y‖^2)*(n.choose j:ℝ) := by
  let A := (‖x‖^2+‖y‖^2)
  let B := 2*(x.re*y.re+x.im*y.im)
  calc
    _ = A/2^n * (∑ b ∈ range (n+1), (n.choose b:ℝ)*K n b j*K n b j) +
        B/2^n * (∑ b ∈ range (n+1), (n.choose b:ℝ)*K n b j*K n b (n-j)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      rw [amp_sq,K_flip n b j (mem_range_succ_iff.mp hb) (by omega)]
      unfold A B
      ring
    _ = _ := by
      rw [K_orth,K_orth,if_pos rfl,if_neg (by omega : n-j ≠ j)]
      unfold A
      field_simp
      ring

theorem fee_pos (n b : ℕ) : 0 < fee n b := by unfold fee; positivity

theorem majorant (n b : ℕ) (hn : 5 ≤ n) (hb : b ≤ n) :
    (fee n b)⁻¹ ≤ 2*K n b 0^2 - (3/(4*n:ℝ))*K n b 1^2 + (1/(2*n^2:ℝ))*K n b 2^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ (17-8*t n b+t n b^2)/8 := by
      rw [inv_le_iff_one_le_mul₀ (fee_pos n b),fee]
      linarith only [sq_nonneg (t n b ^ 2 - 4*t n b + 1)]
    _ = _ := by
      rw [K0,K1 _ _ hb,K2 _ _ hb,t]
      field_simp
      ring

theorem fee_moment (n : ℕ) (hn : 5 ≤ n) (x y : ℂ) :
    ∑ b ∈ range (n+1), ‖amp n b x y‖^2 * (fee n b)⁻¹ ≤
      3/2 * (‖x‖^2 + ‖y‖^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine le_trans (b := ∑ b ∈ range (n+1),
    (2*(‖amp n b x y‖^2*K n b 0^2) - (3/(4*n:ℝ))*(‖amp n b x y‖^2*K n b 1^2)
    + (1/(2*n^2:ℝ))*(‖amp n b x y‖^2*K n b 2^2))) ?_ ?_
  · refine sum_le_sum fun b hb => ?_
    convert mul_le_mul_of_nonneg_left (majorant n b hn (mem_range_succ_iff.mp hb))
      (sq_nonneg ‖amp n b x y‖) using 1
    ring
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    moment n 0 (by omega),moment n 1 (by omega),moment n 2 (by omega),Nat.choose_zero_right,
    Nat.cast_one,Nat.choose_one_right,choose2]
  field_simp
  linarith only [sq_nonneg ‖x‖,sq_nonneg ‖y‖]

end Strichartz.Free.Stability.Hermite.Four
