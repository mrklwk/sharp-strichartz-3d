module

public import Strichartz.HermiteCentral
import all Strichartz.HermiteCentral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Krawtchouk change of basis, with its orthogonality and endpoints. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset Polynomial Real

def gen (n i : ℕ) : ℝ[X] := (1-X)^i * (1+X)^(n-i)
def K (n i r : ℕ) : ℝ := (gen n i).coeff r

private theorem coeff_scale (n r : ℕ) (y : ℝ) :
    ((C y * X + 1)^n).coeff r = y^r * n.choose r := by
  rw [add_pow,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,one_pow,mul_one,mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,
    coeff_C_mul_X_pow]
  rw [sum_eq_single r]
  · simp
  · intro i _ h
    simp [h.symm]
  · simp only [mem_range,not_lt]
    intro h
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]

theorem K_first (n r : ℕ) : K n 0 r = n.choose r := by
  simp only [K,gen,pow_zero,one_mul,Nat.sub_zero,coeff_one_add_X_pow]

theorem K_last (n r : ℕ) : K n n r = (-1)^r * n.choose r := by
  rw [K,gen,Nat.sub_self,pow_zero,mul_one,← coeff_scale]
  simp [sub_eq_add_neg,add_comm]

private theorem polynomial_identity (n : ℕ) (y : ℝ) :
    (∑ i ∈ range (n+1), C ((n.choose i:ℝ)*(gen n i).eval y) * gen n i) =
    C ((2:ℝ)^n) * (C y * X + 1)^n := by
  have he : C (2:ℝ) * (C y * X + 1) = (C (1-y)*(1-X)) + (C (1+y)*(1+X)) := by
    rw [map_sub,map_add,map_one]
    rw [show C (2:ℝ) = (2:ℝ[X]) by simpa using (map_ofNat (C : ℝ →+* ℝ[X]) 2)]
    ring
  rw [map_pow,← mul_pow,he,add_pow]
  apply sum_congr rfl
  intro i _
  simp only [gen,eval_mul,eval_pow,eval_sub,eval_add,eval_one,eval_X,map_mul,map_pow,
    map_natCast,mul_pow]
  ring

private theorem evaluated (n r : ℕ) (y : ℝ) :
    ∑ i ∈ range (n+1), (n.choose i:ℝ)*K n i r*(gen n i).eval y =
      2^n*(n.choose r:ℝ)*y^r := by
  have h := congrArg (lcoeff ℝ r) (polynomial_identity n y)
  rw [map_sum] at h
  simp only [lcoeff_apply,coeff_C_mul,coeff_scale] at h
  unfold K
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem K_orth (n r s : ℕ) :
    ∑ i ∈ range (n+1), (n.choose i:ℝ)*K n i r*K n i s =
      if s=r then 2^n*(n.choose r:ℝ) else 0 := by
  have he : (∑ i ∈ range (n+1), C ((n.choose i:ℝ)*K n i r)*gen n i) =
      C (2^n*(n.choose r:ℝ))*X^r := by
    apply Polynomial.funext
    intro y
    rw [← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul,eval_C,eval_pow,eval_X,evaluated]
  have h := congrArg (lcoeff ℝ s) he
  rw [map_sum] at h
  simpa only [lcoeff_apply,coeff_C_mul,coeff_X_pow,mul_ite,mul_zero,mul_one,K] using h

def R (n i r : ℕ) := K n i r * √(n.choose i:ℝ) / √((2:ℝ)^n * n.choose r)

theorem R_orth (n r s : ℕ) (hr : r ≤ n) :
    ∑ i ∈ range (n+1), R n i r * R n i s = if s=r then 1 else 0 := by
  have he (i : ℕ) : R n i r * R n i s =
      ((n.choose i:ℝ)*K n i r*K n i s) /
        (√((2:ℝ)^n * n.choose r) * √((2:ℝ)^n * n.choose s)) := by
    rw [R,R,div_mul_div_comm,mul_mul_mul_comm,← sq,sq_sqrt (by positivity)]
    ring
  simp_rw [he]
  rw [← sum_div,K_orth]
  split
  · subst s
    have hh := Nat.choose_pos hr
    rw [← sq,sq_sqrt (by positivity),div_self (by positivity)]
  · rw [zero_div]

theorem R_edges (n r : ℕ) (hr : r ≤ n) :
    R n 0 r ^ 2 = n.choose r / (2:ℝ)^n ∧ R n n r ^ 2 = n.choose r / (2:ℝ)^n := by
  have hh := Nat.choose_pos hr
  simp only [R,K_first,K_last,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,sqrt_one,
    mul_one,div_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 2^n * n.choose r),
    mul_pow,show ((-1:ℝ)^r)^2=1 by rw [← pow_mul,Nat.mul_comm r 2,pow_mul]; norm_num,one_mul]
  all_goals constructor <;> field_simp

end Strichartz.Free.Stability.Hermite
