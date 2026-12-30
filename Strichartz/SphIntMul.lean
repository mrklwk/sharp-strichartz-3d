module

public import Strichartz.SphIntMulDen
import all Strichartz.SphIntMulDen

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Correctness of the integer angular coefficient

The two integer accumulators evaluate the even and odd traces after
clearing their common denominator. Their absolute difference gives
the exact absolute coefficient, including when a parity constraint fails.
-/
open Finset
namespace Strichartz.Free.Gauss.Zonal

namespace IntMul

private def term (a b c i j : ℕ) : ℚ :=
  let m := a-2*i
  let n := b-2*j
  if c ≤ m+n ∧ c%2 = (m+n)%2 then
    sphTrace a i * sphTrace b j * (Nat.fast_choose (m+n) m : ℚ) * sphBeta ((m+n-c)/2) c
  else 0

private theorem formula (a b c : ℕ) :
    sphMul a b c = if c ≤ a+b ∧ c%2 = (a+b)%2 then
      ∑ i ∈ range (a/2+1), ∑ j ∈ range (b/2+1), term a b c i j else 0 := rfl

private theorem term_scaled (a b c i j : ℕ) (hc : c%2 = (a+b)%2)
    (hi : i ≤ a/2) (hj : j ≤ b/2) :
    (term a b c i j:ℝ) * (fastDiv a b c:ℝ) =
      (-1:ℝ)^(i+j) * (number a b c i j:ℝ) := by
  have hp : c%2 = (a-2*i+(b-2*j))%2 := by omega
  have hn : (den a b c i j:ℝ) ≠ 0 := by exact_mod_cast (den_pos a b c i j).ne'
  simp only [term,number,hp,and_true]
  split
  · rw [Nat.cast_mul,Nat.cast_div (den_dvd a b c i j hi hj) hn,bin_eq,trace_eval,
      trace_eval,beta_eval,pow_add]
    simp only [den,Nat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_neg,Rat.cast_inv,Rat.cast_one,div_eq_mul_inv,mul_inv]
    ring
  · simp

private theorem term_difference (a b c i j : ℕ) (hc : c%2 = (a+b)%2)
    (hi : i ≤ a/2) (hj : j ≤ b/2) :
    (term a b c i j:ℝ) * (fastDiv a b c:ℝ) =
      ((if (i+j)%2 = 0 then number a b c i j else 0 : ℕ):ℝ) -
      ((if (i+j)%2 = 1 then number a b c i j else 0 : ℕ):ℝ) := by
  rw [term_scaled a b c i j hc hi hj]
  by_cases h : (i+j)%2 = 0
  · rw [(Nat.even_iff.mpr h).neg_one_pow,if_pos h,if_neg (by omega)]
    simp
  · have hh : (i+j)%2 = 1 := by omega
    rw [(Nat.odd_iff.mpr hh).neg_one_pow,if_neg h,if_pos hh]
    simp

private theorem loop_sum (n : ℕ) (f : ℕ → ℕ) :
    (loop n f : ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    rw [sum_range_succ,← ih,← Nat.cast_add]
    rfl

theorem parts (a b c : ℕ) (h : c ≤ a+b ∧ c%2 = (a+b)%2) :
    (sphMul a b c:ℝ) * (fastDiv a b c:ℝ) =
      (part a b c 0:ℝ) - (part a b c 1:ℝ) := by
  rw [formula,if_pos h]
  simp only [part,loop_sum,Rat.cast_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    term_difference a b c i j h.2 (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)

private theorem difference (u v : ℕ) :
    |(u:ℝ)-v| = ((u-v+(v-u) : ℕ):ℝ) := by
  rcases le_total v u with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [abs_sub_comm,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

theorem exact_abs (a b c : ℕ) :
    |(sphMul a b c:ℝ)| * (fastDiv a b c:ℝ) = (fastAng a b c:ℝ) := by
  rw [fastAng]
  split
  next h =>
    have ht := congrArg abs (parts a b c h)
    rwa [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ fastDiv a b c by positivity),difference] at ht
  next h => simp [formula,h]

end IntMul

theorem fastAng_eq (a b c : ℕ) :
    |(sphMul a b c:ℝ)| = (fastAng a b c:ℝ) / (fastDiv a b c:ℝ) :=
  (eq_div_iff (by exact_mod_cast (fastDiv_pos a b c).ne')).mpr (IntMul.exact_abs a b c)

theorem fastAng_bound (a b c : ℕ) :
    (sphMul a b c:ℝ) ≤ (fastAng a b c:ℝ) / (fastDiv a b c:ℝ) :=
  (le_abs_self _).trans_eq (fastAng_eq a b c)

end Strichartz.Free.Gauss.Zonal
