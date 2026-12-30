module

public import Strichartz.OuterMass
import all Strichartz.OuterMass
public import Mathlib.Algebra.Polynomial.Derivative
import all Mathlib.Algebra.Polynomial.Derivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset Polynomial

theorem K_integer (n k b : ℕ) : ∃ z : ℤ, (z:ℝ) = K n k b := by
  refine ⟨∑ i ∈ range (b+1), (-1:ℤ)^i * k.choose i * (n-k).choose (b-i),?_⟩
  rw [← Kq_cast,Kq]
  push_cast
  rfl

theorem recurrence (n k : ℕ) (hk : k < n) :
    (n:ℝ[X])*gen n k - 2*(X*derivative (gen n k)) =
    ((n-k:ℕ):ℝ[X])*gen n (k+1) + (k:ℝ[X])*gen n (k-1) := by
  have hh : (n:ℝ[X])= (k:ℝ[X])+(↑(n-k:ℕ) : ℝ[X]) := by
    rw [← Nat.cast_add,Nat.add_sub_of_le hk.le]
  cases k with
  | zero =>
    simp only [gen,Nat.sub_zero,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,
      derivative_pow,derivative_add,derivative_one,derivative_X,zero_add,mul_one]
    rw [show n=n-1+1 by omega] -- separate the last factor
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    simp only [C_eq_natCast]
    ring
  | succ k =>
    have hp : (1+X:ℝ[X])^(n-(k+1)) =
        (1+X)^(n-(k+1)-1)*(1+X) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hq : (1+X:ℝ[X])^(n-k) = (1+X)^(n-(k+1))*(1+X) := by
      rw [← pow_succ, show n-(k+1)+1=n-k by omega]
    unfold gen
    rw [hh,derivative_mul,derivative_pow,derivative_pow,Nat.succ_sub_one,
      show n-(k+1+1)=n-(k+1)-1 by omega,hq,hp,pow_succ (1-X:ℝ[X]) (k+1),
      pow_succ (1-X:ℝ[X]) k]
    simp only [derivative_add,derivative_sub,derivative_one,derivative_X]
    simp only [C_eq_natCast]
    ring

theorem K_rec (n b k : ℕ) (hk : k < n) :
    ((n-k:ℕ):ℝ)*K n (k+1) b = (n-2*(b:ℝ))*K n k b - k*K n (k-1) b := by
  have h := congrArg (fun f : ℝ[X] => f.coeff b) (recurrence n k hk)
  have hd : (X*derivative (gen n k)).coeff b = K n k b * b := by
    cases b with
    | zero => simp
    | succ b => rw [coeff_X_mul,coeff_derivative,K]; push_cast;ring
  simp only [coeff_add,coeff_sub,← C_eq_natCast,← C_ofNat,coeff_C_mul,hd] at h
  unfold K at *
  linarith only [h]

theorem K_one (n b : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*K n 1 b = (n-2*(b:ℝ))*n.choose b := by
  simpa [K_first] using K_rec n b 0 hn

theorem K_three (n b : ℕ) (hn : 3 ≤ n) :
    (n-1:ℝ)*(n-2:ℝ)*K n 3 b = ((n-2*(b:ℝ))^2-3*n+2)*K n 1 b := by
  have h₁ := K_one n b (by omega)
  have h₂ := K_rec n b 1 (by omega)
  have h₃ := K_rec n b 2 (by omega)
  rw [K_first,Nat.cast_sub (by omega)] at h₂
  rw [Nat.cast_sub (by omega)] at h₃
  norm_num at h₂ h₃
  linarith only [h₁,congrArg ((n-2*(b:ℝ))*·) h₂,congrArg (((n:ℝ)-1)*·) h₃]

end Strichartz.Free.Stability.Hermite.Outer
