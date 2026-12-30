module

public import Strichartz.HermiteColumn
import all Strichartz.HermiteColumn
public import Mathlib.Algebra.Polynomial.Reverse
import all Mathlib.Algebra.Polynomial.Reverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Coefficient reversal and convolution for the two circular
coordinates. This avoids every square root in the column criterion. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Polynomial Finset

private theorem degree_neg : natDegree (1-X:ℝ[X]) ≤ 1 := by
  simpa using natDegree_sub_le (1:ℝ[X]) X

private theorem degree_pos : natDegree (1+X:ℝ[X]) ≤ 1 := by
  simpa using natDegree_add_le (1:ℝ[X]) X

private theorem degree_pow {f : ℝ[X]} (hf : f.natDegree ≤ 1) (n : ℕ) :
    (f^n).natDegree ≤ n :=
  natDegree_pow_le.trans ((Nat.mul_le_mul_left n hf).trans_eq (Nat.mul_one n))

private theorem reflect_pow {f : ℝ[X]} (hf : f.natDegree ≤ 1) (n : ℕ) :
    reflect n (f^n) = (reflect 1 f)^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ,reflect_mul _ _ (degree_pow hf n) hf,ih,pow_succ]

theorem reflect_gen (n i : ℕ) (hi : i ≤ n) :
    reflect n (gen n i) = C ((-1:ℝ)^i) * gen n i := by
  have h₁ : reflect 1 (1-X:ℝ[X]) = C (-1:ℝ)*(1-X) := by
    rw [reflect_sub,reflect_one,reflect_one_X,pow_one,map_neg,map_one]
    ring
  have h₂ : reflect 1 (1+X:ℝ[X]) = 1+X := by
    rw [reflect_add,reflect_one,reflect_one_X,pow_one,add_comm]
  have h := reflect_mul _ _ (degree_pow degree_neg i) (degree_pow degree_pos (n-i))
  rw [Nat.add_sub_of_le hi,reflect_pow degree_neg,reflect_pow degree_pos,h₁,h₂,mul_pow,
    mul_assoc,← map_pow] at h
  exact h

theorem gen_degree (n i : ℕ) (hi : i ≤ n) : (gen n i).natDegree ≤ n :=
  natDegree_mul_le.trans ((add_le_add (degree_pow degree_neg i)
    (degree_pow degree_pos (n-i))).trans_eq (Nat.add_sub_of_le hi))

theorem gen_mul (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    gen a i * gen b j = gen (a+b) (i+j) := by
  unfold gen
  rw [show a+b-(i+j)=a-i+(b-j) by omega,pow_add,pow_add]
  ring

theorem K_conv (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ∑ r ∈ cols a b, K a i r * K b j r = (-1)^j * K (a+b) (i+j) b := by
  have he : (gen a i * reflect b (gen b j)).coeff b = (-1:ℝ)^j*K (a+b) (i+j) b := by
    rw [reflect_gen b j hj,mul_left_comm,gen_mul a b i j hi hj,coeff_C_mul,K]
  rw [←he,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans (sum_subset (s₂:=range (b+1)) (range_mono (by simp)) ?_) ?_
  · intro r hr hn
    have ha : a < r := by
      by_contra! h
      exact hn (mem_range_succ_iff.mpr (le_min h (mem_range_succ_iff.mp hr)))
    rw [K,coeff_eq_zero_of_natDegree_lt ((gen_degree a i hi).trans_lt ha),zero_mul]
  · apply sum_congr rfl
    intro r hr
    rw [coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self (mem_range_succ_iff.mp hr)]
    rfl

end Strichartz.Free.Stability.Hermite
