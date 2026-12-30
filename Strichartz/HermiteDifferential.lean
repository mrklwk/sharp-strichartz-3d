module

public import Strichartz.HermiteWeightedMatrix
import all Strichartz.HermiteWeightedMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Differential and three-term identities for the actual scaled
probabilists' Hermite polynomials. -/
noncomputable section
open Polynomial Real
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem hermite_derivative_succ (n : ℕ) :
    (hermite (n+1)).derivative = C (n+1:ℤ)*hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ,derivative_sub,derivative_mul,derivative_X,one_mul,ih,derivative_C_mul]
    rw [hermite_succ n]
    push_cast
    simp only [map_add,map_one]
    ring

theorem realHermite_zero : realHermite 0 = 1 := by simp [realHermite]

theorem realHermite_one : realHermite 1 = C (√2)*X := by simp [realHermite]

theorem realHermite_derivative_succ (n : ℕ) :
    (realHermite (n+1)).derivative = C (√2*((n:ℝ)+1))*realHermite n := by
  simp only [realHermite,derivative_comp,derivative_map,hermite_derivative_succ,
    Polynomial.map_mul,Polynomial.map_C,mul_comp,C_comp,derivative_C_mul_X,
    Int.coe_castRingHom,Int.cast_add,Int.cast_natCast,Int.cast_one]
  rw [map_mul]
  ring

theorem realHermite_recurrence (n : ℕ) :
    realHermite (n+2) = C (√2)*X*realHermite (n+1) - C ((n:ℝ)+1)*realHermite n := by
  change realHermite ((n+1)+1) = _
  simp only [realHermite,hermite_succ (n+1),hermite_derivative_succ,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    sub_comp,mul_comp,X_comp,C_comp,Int.coe_castRingHom,Int.cast_add,Int.cast_natCast,Int.cast_one]

theorem realHermite_derivative (n : ℕ) :
    (realHermite n).derivative = C 2*X*realHermite n - C (√2)*realHermite (n+1) := by
  cases n with
  | zero => rw [realHermite_zero,realHermite_one]; simp; rw [← mul_assoc,← map_mul]; norm_num
  | succ n =>
    rw [realHermite_derivative_succ,realHermite_recurrence]
    have hs : C (√2)*C (√2) = (C 2 : ℝ[X]) := by rw [← map_mul]; norm_num
    rw [map_mul]
    linear_combination (X*realHermite (n+1))*hs

end Strichartz.Free.Gauss.Line.Fock.Basis
