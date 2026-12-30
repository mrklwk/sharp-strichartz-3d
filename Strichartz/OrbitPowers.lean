module

public import Strichartz.OrbitMon
import all Strichartz.OrbitMon

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The Krawtchouk change of coordinates for coherent coefficients

The homogeneous polynomial identity uses both variables directly, so it
also covers zero coherent parameters. Comparing the coefficient of X^j
gives the column formula. The square roots of the factorials then convert
the binomial weights to the orthogonal matrix R.
-/
noncomputable section
open Finset Real
namespace Strichartz.Free.Stability.Hermite
open Gauss.Line.Fock

section Polynomial
open Polynomial

private theorem column_gen (n : ℕ) (x y : ℂ) :
    ∑ i ∈ range (n+1), C ((n.choose i : ℂ) * (x^(n-i) * y^i)) *
      (gen n i).map Complex.ofRealHom = (C (x-y) * X + C (x+y))^n := by
  have he : C (x-y) * X + C (x+y) =
      C y * (1-X) + C x * (1+X) := by
    rw [_root_.map_sub,_root_.map_add]
    ring
  rw [he,add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_one,map_X,_root_.map_mul,_root_.map_pow,
    _root_.map_natCast,mul_pow]
  ring

private theorem binomial_coeff (n j : ℕ) (hj : j ≤ n) (u v : ℂ) :
    ((C u * X + C v)^n).coeff j = u^j * v^(n-j) * n.choose j := by
  rw [add_pow,← lcoeff_apply,_root_.map_sum]
  simp only [lcoeff_apply,mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_range_succ_iff.mpr hj)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

theorem K_power (n j : ℕ) (hj : j ≤ n) (x y : ℂ) :
    ∑ i ∈ range (n+1), ((n.choose i : ℂ) * (x^(n-i) * y^i)) * (K n i j:ℂ) =
      (x-y)^j * (x+y)^(n-j) * n.choose j := by
  have h := congrArg (lcoeff ℂ j) (column_gen n x y)
  rw [_root_.map_sum] at h
  simp only [lcoeff_apply,coeff_C_mul,coeff_map,binomial_coeff n j hj] at h
  exact h

end Polynomial

private theorem root_fact (n i : ℕ) (hi : i ≤ n) :
    (↑√(n.factorial:ℝ):ℂ) =
      (↑√(n.choose i:ℝ):ℂ) * ↑√(i.factorial:ℝ) * ↑√((n-i).factorial:ℝ) := by
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← sqrt_mul (by positivity),
    ← sqrt_mul (by positivity)]
  exact congrArg (fun r : ℝ => (↑√r:ℂ))
    (by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm)

private theorem normalized_pair (n i : ℕ) (hi : i ≤ n) (x y : ℂ) :
    (mon x (n-i) * mon y i) * (↑√(n.factorial:ℝ):ℂ) =
      (x^(n-i) * y^i) * (↑√(n.choose i:ℝ):ℂ) := by
  have hf (m : ℕ) : (↑√(m.factorial:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (show (0:ℝ) < m.factorial by
      exact_mod_cast Nat.factorial_pos m)).ne'
  rw [mon,mon,root_fact n i hi]
  field_simp [hf]

private theorem root_scale (n j : ℕ) :
    (↑√((2:ℝ)^n * n.choose j):ℂ) * ((↑√2:ℂ)/2)^n = ↑√(n.choose j:ℝ) := by
  have h : √((2:ℝ)^n) = (√2)^n := by
    have he := sqrt_sq (show (0:ℝ) ≤ (√2)^n by positivity)
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul,sq_sqrt (by norm_num)] at he
    exact he
  have hr : √((2:ℝ)^n * n.choose j) * (√2/2)^n = √(n.choose j:ℝ) := by
    rw [sqrt_mul (by positivity),h,mul_right_comm,← mul_pow,
      ← mul_div_assoc,← sq,sq_sqrt (by norm_num)]
    norm_num
  exact_mod_cast hr

private theorem root_choose_sq (n i : ℕ) :
    (↑√(n.choose i:ℝ):ℂ)^2 = n.choose i := by
  exact_mod_cast sq_sqrt (Nat.cast_nonneg (α := ℝ) (n.choose i))

private theorem column_term (n j : ℕ) (hj : j ≤ n) (x y : ℂ) (i : ℕ) (hi : i ≤ n) :
    (R n i j:ℂ) * (mon x (n-i) * mon y i) *
      ((↑√((2:ℝ)^n * n.choose j):ℂ) * ↑√(n.factorial:ℝ)) =
      ((n.choose i:ℂ) * (x^(n-i) * y^i)) * (K n i j:ℂ) := by
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hn : (↑√((2:ℝ)^n * n.choose j):ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (show (0:ℝ) < 2^n * n.choose j by positivity)).ne'
  rw [mul_mul_mul_comm,normalized_pair n i hi,R,Complex.ofReal_div,Complex.ofReal_mul,
    div_mul_cancel₀ _ hn,← root_choose_sq n i]
  ring

private theorem output_term (n j : ℕ) (hj : j ≤ n) (x y : ℂ) :
    mon (Basis.mix x y) (n-j) * mon (Basis.mix x (-y)) j *
      ((↑√((2:ℝ)^n * n.choose j):ℂ) * ↑√(n.factorial:ℝ)) =
      (x-y)^j * (x+y)^(n-j) * n.choose j := by
  rw [mul_comm (↑√((2:ℝ)^n * n.choose j):ℂ),← mul_assoc,normalized_pair n j hj]
  let z : ℂ := ↑√2 / 2
  have hz : z^(n-j) * z^j = z^n := by rw [← pow_add,Nat.sub_add_cancel hj]
  calc
    _ = (x-y)^j * (x+y)^(n-j) *
        (((↑√((2:ℝ)^n * n.choose j):ℂ) * (z^(n-j) * z^j)) * ↑√(n.choose j:ℝ)) := by
      unfold Basis.mix z
      rw [← sub_eq_add_neg,mul_pow,mul_pow]
      ring
    _ = _ := by
      rw [hz]
      unfold z
      rw [root_scale,← sq,root_choose_sq]

theorem R_power (n j : ℕ) (hj : j ≤ n) (x y : ℂ) :
    ∑ i ∈ range (n+1), (R n i j : ℂ) * (mon x (n-i) * mon y i) =
      mon (Basis.mix x y) (n-j) * mon (Basis.mix x (-y)) j := by
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn : (↑√((2:ℝ)^n * n.choose j):ℂ) * ↑√(n.factorial:ℝ) ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < √((2:ℝ)^n * n.choose j) * √(n.factorial:ℝ) by positivity).ne'
  apply mul_right_cancel₀ hn
  rw [sum_mul,output_term n j hj,← K_power n j hj]
  exact sum_congr rfl fun i hi => column_term n j hj x y i (mem_range_succ_iff.mp hi)

end Strichartz.Free.Stability.Hermite
