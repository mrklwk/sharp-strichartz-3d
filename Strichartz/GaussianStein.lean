module

public import Strichartz.GaussianPolynomialIntegral
import all Strichartz.GaussianPolynomialIntegral
public import Mathlib.Algebra.Polynomial.Derivative
import all Mathlib.Algebra.Polynomial.Derivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian integration by parts for every polynomial, deduced from
the exact power moments. No limiting boundary assumption is needed. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped Nat
namespace Strichartz.GaussianMoments

theorem power_moment_step {b : ℝ} (hb : 0 < b) (n : ℕ) :
    2*b*(∫ x : ℝ, x^(n+2)*exp (-b*x^2)) =
      ((n:ℝ)+1)*(∫ x : ℝ, x^n*exp (-b*x^2)) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [show k+k+2 = 2*(k+1) by omega,show k+k = 2*k by omega,
      even_power_integral hb,even_power_integral hb]
    rw [show 2*(k+1)-1 = 2*k+1 by omega,Nat.doubleFactorial_add_one]
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
  · rw [show 2*k+1+2 = 2*(k+1)+1 by omega,odd_power_integral,odd_power_integral]
    ring

def gaussianFunctional {b : ℝ} (hb : 0 < b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ x : ℝ, P.eval x*exp (-b*x^2)
  map_add' P Q := by
    simp only [Polynomial.eval_add,add_mul]
    exact integral_add (spatial_polynomial_integrable hb P) (spatial_polynomial_integrable hb Q)
  map_smul' c P := by
    simp only [Polynomial.eval_smul,smul_eq_mul,mul_assoc,RingHom.id_apply]
    exact integral_const_mul c _

theorem functional_monomial {b : ℝ} (hb : 0 < b) (n : ℕ) (c : ℝ) :
    gaussianFunctional hb (monomial n c) = c*(∫ x : ℝ, x^n*exp (-b*x^2)) := by
  change (∫ x : ℝ, (monomial n c).eval x*exp (-b*x^2)) = _
  simp only [eval_monomial,mul_assoc,integral_const_mul]

theorem functional_C_mul {b : ℝ} (hb : 0 < b) (c : ℝ) (P : ℝ[X]) :
    gaussianFunctional hb (C c*P) = c*gaussianFunctional hb P := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem gaussian_stein {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    gaussianFunctional hb P.derivative = 2*b*gaussianFunctional hb (X*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add,mul_add,hP,hQ]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [derivative_monomial,Nat.cast_zero,mul_zero,map_zero]
      rw [X_mul_monomial,functional_monomial]
      have hz := odd_power_integral b 0
      norm_num at hz
      simp only [Nat.zero_add,pow_one,neg_mul,hz,mul_zero]
    | succ n =>
      rw [derivative_monomial_succ,X_mul_monomial,functional_monomial,functional_monomial]
      have hs := power_moment_step hb n
      linear_combination c*hs.symm

end Strichartz.GaussianMoments
