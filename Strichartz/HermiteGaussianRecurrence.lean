module

public import Strichartz.GaussianStein
import all Strichartz.GaussianStein
public import Strichartz.HermiteDifferential
import all Strichartz.HermiteDifferential

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A uniform three-term recurrence for Gaussian-weighted Hermite norms.
The proof uses polynomial identities and Gaussian integration by parts. -/
noncomputable section
open MeasureTheory Real Polynomial
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.GaussianMoments

private theorem hermite_product_derivative (n : ℕ) :
    (realHermite n*realHermite (n+1)).derivative =
      C 2*(X*(realHermite n*realHermite (n+1))) - C (√2)*(realHermite (n+1))^2 +
        C (√2*((n:ℝ)+1))*(realHermite n)^2 := by
  rw [derivative_mul,realHermite_derivative n,realHermite_derivative_succ]
  ring

private theorem hermite_square_derivative (n : ℕ) :
    (X*(realHermite (n+1))^2).derivative = (realHermite (n+1))^2 +
      C (2*√2*((n:ℝ)+1))*(X*(realHermite n*realHermite (n+1))) := by
  rw [derivative_mul,derivative_X,derivative_pow,realHermite_derivative_succ]
  norm_num only [Nat.cast_ofNat,Nat.add_sub_cancel,one_mul,pow_one,map_mul,map_ofNat]
  ring

private theorem hermite_square_recurrence (n : ℕ) :
    (realHermite (n+2))^2 = C 2*(X^2*(realHermite (n+1))^2) -
      C (2*√2*((n:ℝ)+1))*(X*(realHermite n*realHermite (n+1))) +
      C (((n:ℝ)+1)^2)*(realHermite n)^2 := by
  rw [realHermite_recurrence]
  have hs : (C (√2):ℝ[X])^2 = C 2 := by rw [← map_pow]; norm_num
  norm_num only [map_ofNat] at hs
  simp only [map_mul,map_pow,map_ofNat]
  linear_combination (X^2*(realHermite (n+1))^2)*hs

theorem raw_gaussian_recurrence {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b*gaussianFunctional hb ((realHermite (n+2))^2) =
      (2*(n:ℝ)+3)*gaussianFunctional hb ((realHermite (n+1))^2) +
      (b-2)*((n:ℝ)+1)^2*gaussianFunctional hb ((realHermite n)^2) := by
  have h1 := gaussian_stein hb (realHermite n*realHermite (n+1))
  rw [hermite_product_derivative,map_add,map_sub,functional_C_mul,functional_C_mul,
    functional_C_mul] at h1
  have h2 := gaussian_stein hb (X*(realHermite (n+1))^2)
  rw [hermite_square_derivative,map_add,functional_C_mul] at h2
  rw [show X*(X*(realHermite (n+1))^2) = X^2*(realHermite (n+1))^2 by ring] at h2
  have h3 := congrArg (gaussianFunctional hb) (hermite_square_recurrence n)
  rw [map_add,map_sub,functional_C_mul,functional_C_mul,functional_C_mul] at h3
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination b*h3-h2+(√2*((n:ℝ)+1))*h1 +
    (((n:ℝ)+1)*gaussianFunctional hb ((realHermite (n+1))^2) -
      ((n:ℝ)+1)^2*gaussianFunctional hb ((realHermite n)^2))*hs

def gaussianDiagonal (b : ℝ) (n : ℕ) : ℝ :=
  (∫ x : ℝ, (realHermite n).eval x^2*exp (-b*x^2))/(√π*(n.factorial:ℝ))

theorem gaussian_diagonal_nonneg (b : ℝ) (n : ℕ) : 0 ≤ gaussianDiagonal b n := by
  unfold gaussianDiagonal
  apply div_nonneg
  · exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le
  · positivity

theorem gaussian_diagonal_recurrence {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b*((n:ℝ)+2)*gaussianDiagonal b (n+2) =
      (2*(n:ℝ)+3)*gaussianDiagonal b (n+1)+(b-2)*((n:ℝ)+1)*gaussianDiagonal b n := by
  have h := raw_gaussian_recurrence hb n
  change b*(∫ x : ℝ, ((realHermite (n+2))^2).eval x*exp (-b*x^2)) = _ at h
  simp only [gaussianFunctional,LinearMap.coe_mk,AddHom.coe_mk,eval_pow] at h
  unfold gaussianDiagonal
  rw [show n+2 = (n+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+1+1 ≠ 0 := by positivity
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  simp only [Nat.add_assoc,Nat.reduceAdd,neg_mul] at h ⊢
  linear_combination ((n:ℝ)+2)*h

end Strichartz.Free.Gauss.Line.Fock.Basis
