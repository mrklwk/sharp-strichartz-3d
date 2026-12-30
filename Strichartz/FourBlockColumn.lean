module

public import Strichartz.OrbitPowers
import all Strichartz.OrbitPowers
public import Strichartz.BasisColumnOdd
import all Strichartz.BasisColumnOdd
public import Strichartz.HermiteConvolution
import all Strichartz.HermiteConvolution

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Evaluation of invariant columns along the line (Y,W)=(u,-u).
The coefficients are in the normalized circular Hermite basis. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset Polynomial Real

theorem reciprocal (n k i : ℕ) (hk : k ≤ n) :
    (n.choose i:ℝ)*K n i k = (n.choose k:ℝ)*K n k i := by
  have h : (∑ j ∈ range (n+1), C ((n.choose j:ℂ)*(K n j k:ℂ))*X^j) =
      C (n.choose k:ℂ)*(gen n k).map Complex.ofRealHom := by
    apply Polynomial.funext
    intro z
    rw [← coe_evalRingHom,_root_.map_sum]
    simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X,gen,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,map_X,Polynomial.map_one,
      eval_sub,eval_add,eval_one]
    simpa only [one_pow,one_mul,mul_assoc,mul_comm,mul_left_comm] using K_power n k hk 1 z
  have he := congrArg (lcoeff ℂ i) h
  rw [_root_.map_sum] at he
  simp only [lcoeff_apply,coeff_X_pow,coeff_C_mul,coeff_map,mul_ite,mul_zero,mul_one,
    Complex.ofRealHom_eq_coe,sum_ite_eq] at he
  apply Complex.ofReal_injective
  by_cases hi : i ≤ n
  · rw [if_pos (mem_range_succ_iff.mpr hi)] at he
    simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,K] using he
  simp [K,Nat.choose_eq_zero_of_lt (not_le.mp hi),coeff_eq_zero_of_natDegree_lt
    ((gen_degree n k hk).trans_lt (not_le.mp hi))]

theorem rotation_coeff (n k i : ℕ) (hk : k ≤ n) :
    √(n.choose i:ℝ)*R n i k = R n 0 k * K n k i := by
  rw [R,R,K_first,Nat.choose_zero_right,Nat.cast_one,sqrt_one,mul_one,← mul_div_assoc,
    mul_left_comm,← sq,sq_sqrt (Nat.cast_nonneg _),div_mul_eq_mul_div,
    mul_comm (K n i k),reciprocal n k i hk]

def sign (a b : ℕ) (i : Index) :=
  (-1:ℝ)^i.2 * (√(a.choose i.1:ℝ)*√(b.choose i.2:ℝ))

theorem signed_column (a b j r : ℕ) (hr : r ∈ cols a b) :
    ∑ i ∈ antidiagonal j, sign a b i * Z a b i r =
      K (a+b) b j * Z a b (0,0) r := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp (mem_range_succ_iff.mp hr)
  have h : gen a r * gen b (b-r) = gen (a+b) b := by
    rw [gen_mul _ _ _ _ ha (Nat.sub_le _ _),Nat.add_sub_of_le hb]
  rw [K,← h,coeff_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change sign a b i * Z a b i r = K a r i.1*K b (b-r) i.2*Z a b (0,0) r
  rw [sign,Z,Z,mul_assoc ((-1:ℝ)^i.2),mul_mul_mul_comm (√(a.choose i.1:ℝ)),
    rotation_coeff _ _ _ ha,rotation_coeff _ _ _ hb,K_rev hb]
  ring

def synthesis (a b : ℕ) (u : ℕ → ℂ) (i : Index) :=
  ∑ r ∈ cols a b, (Z a b i r:ℂ)*u r

theorem signed_sum (a b j : ℕ) (u : ℕ → ℂ) :
    ∑ i ∈ antidiagonal j, (sign a b i:ℂ)*synthesis a b u i =
      (K (a+b) b j:ℂ)*synthesis a b u (0,0) := by
  simp only [synthesis,mul_sum,← mul_assoc,← Complex.ofReal_mul]
  rw [sum_comm]
  simp only [← sum_mul,← Complex.ofReal_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [signed_column a b j r hr]

theorem sign_mass (a b j : ℕ) :
    ∑ i ∈ antidiagonal j, sign a b i ^ 2 = (a+b).choose j := by
  rw [Nat.add_choose_eq,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ((-1:ℝ)^i.2)^2 = 1 := by rw [← pow_mul,Nat.mul_comm i.2 2,pow_mul];norm_num
  rw [sign,mul_pow,h,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul,one_mul]

end Strichartz.Free.Stability.Hermite.Four
