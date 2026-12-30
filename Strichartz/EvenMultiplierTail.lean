module

public import Strichartz.EvenMultiplierDiagonalFormula
import all Strichartz.EvenMultiplierDiagonalFormula
public import Strichartz.HermiteGaussianFactor
import all Strichartz.HermiteGaussianFactor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The linear majorant bounds every Hermite degree at least eight. -/
noncomputable section
open Real Polynomial
namespace Strichartz.Schmidt.Replace
open Free.Gauss.Line.Fock.Basis

theorem even_diagonal_linear (n : ℕ) :
    (polynomialMatrix evenPolynomial n n).re ≤
      251/100000+28/25*gaussianDiagonal (5/3) n := by
  let P : ℝ[X] := C (251/100000)*X^0+C (28/25)*X^1
  have h := polynomial_diagonal_mono evenPolynomial P (by
    intro v hv hv'
    simpa only [P,even_polynomial_eval,eval_add,eval_mul,eval_C,eval_pow,
      eval_X,pow_zero,mul_one,pow_one] using even_linear hv hv') n
  simp only [P,polynomial_diagonal_add,polynomial_monomial_diagonal] at h
  norm_num only [Nat.cast_zero,mul_zero,zero_div,add_zero,gaussian_diagonal_unit,
    mul_one,Nat.cast_one] at h
  convert h using 1

theorem even_diagonal_tail (n : ℕ) (hn : 8 ≤ n) :
    (polynomialMatrix evenPolynomial n n).re ≤ (201/1000:ℝ) := by
  have hm := gaussian_diagonal_antitone (b:=5/3) (by norm_num) (by norm_num) hn
  have hr : 1/√(5/3:ℝ) ≤ 31/40 :=
    (inverse_sqrt_bounds (l:=0) (by norm_num : (0:ℝ) < 5/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have he := gaussian_diagonal_factor (by norm_num : (0:ℝ) < 5/3) 8
  norm_num only [gaussianFactor,Real.sqrt_one] at he
  have hb := even_diagonal_linear n
  rw [he] at hm
  simp only [div_eq_mul_inv] at hm hr hb ⊢
  linarith only [hm,hr,hb]

end Strichartz.Schmidt.Replace
