module

public import Strichartz.HermiteGaussianRecurrence
import all Strichartz.HermiteGaussianRecurrence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Initial values and identification of the normalized recurrence with
the actual Gaussian-weighted Hermite matrix. -/
noncomputable section
open MeasureTheory Real Polynomial
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

theorem gaussian_diagonal_zero {b : ℝ} (hb : 0 < b) :
    gaussianDiagonal b 0 = 1/√b := by
  have hi := even_power_integral hb 0
  norm_num only [Nat.mul_zero,pow_zero,one_mul,Nat.sub_zero,Nat.cast_one,
    Nat.doubleFactorial,zero_tsub,mul_one] at hi
  unfold gaussianDiagonal
  rw [realHermite_zero]
  norm_num only [eval_one,one_pow,one_mul,Nat.factorial_zero,Nat.cast_one,mul_one]
  simp only [neg_mul] at hi ⊢
  rw [hi]
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp

theorem gaussian_diagonal_one {b : ℝ} (hb : 0 < b) :
    gaussianDiagonal b 1 = 1/(b*√b) := by
  have hi := even_power_integral hb 1
  norm_num at hi
  unfold gaussianDiagonal
  rw [realHermite_one]
  simp only [eval_mul,eval_C,eval_X,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Nat.factorial_one,Nat.cast_one,mul_one,mul_assoc,integral_const_mul]
  simp only [neg_mul] at hi ⊢
  rw [hi]
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp

theorem gaussian_diagonal_matrix {r : ℝ} (hr : -1 < r) (n : ℕ) :
    matrixEntry r n n = (gaussianDiagonal (1+r) n:ℂ) := by
  rw [matrix_formula hr]
  congr 1
  rw [gaussianDiagonal,← polynomial_integral (by linarith : 0 < 1+r)]
  simp only [← pow_two]
  have hn : √(n.factorial:ℝ)*√(n.factorial:ℝ) = (n.factorial:ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
  rw [mul_assoc,hn]
  simp only [eval_pow]

theorem gaussian_three_two : gaussianDiagonal 3 2 = 1/(3*√3) := by
  have h := gaussian_diagonal_recurrence (b:=3) (by norm_num) 0
  rw [gaussian_diagonal_zero (by norm_num),gaussian_diagonal_one (by norm_num)] at h
  norm_num at h
  have h3 : √3 ≠ 0 := by positivity
  field_simp at h ⊢
  linarith

theorem gaussian_three_three : gaussianDiagonal 3 3 = 7/(27*√3) := by
  have h := gaussian_diagonal_recurrence (b:=3) (by norm_num) 1
  rw [gaussian_three_two,gaussian_diagonal_one (by norm_num)] at h
  norm_num at h
  have h3 : √3 ≠ 0 := by positivity
  field_simp at h ⊢
  linarith

theorem gaussian_three_four : gaussianDiagonal 3 4 = 19/(81*√3) := by
  have h := gaussian_diagonal_recurrence (b:=3) (by norm_num) 2
  rw [gaussian_three_three,gaussian_three_two] at h
  norm_num at h
  have h3 : √3 ≠ 0 := by positivity
  field_simp at h ⊢
  linarith

end Strichartz.Free.Gauss.Line.Fock.Basis
