module

public import Strichartz.BernsteinElevation
import all Strichartz.BernsteinElevation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Finset
namespace Strichartz.GaussianMoments

theorem polynomial_add (n : ℕ) (a b : ℕ → ℝ) (v : ℝ) :
    polynomial n (fun j => a j+b j) v = polynomial n a v+polynomial n b v := by
  simp only [polynomial,mul_add,sum_add_distrib]

theorem polynomial_sub (n : ℕ) (a b : ℕ → ℝ) (v : ℝ) :
    polynomial n (fun j => a j-b j) v = polynomial n a v-polynomial n b v := by
  simp only [polynomial,mul_sub,sum_sub_distrib]

theorem polynomial_const (n : ℕ) (a v : ℝ) :
    polynomial n (fun _ => a) v = a := by
  unfold polynomial
  rw [← sum_mul,basis_sum,one_mul]

theorem polynomial_const_mul (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (v : ℝ) :
    polynomial n (fun j => a*b j) v = a*polynomial n b v := by
  unfold polynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

theorem polynomial_linear {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    polynomial n (fun j => (j:ℝ)/n) v = v := by
  simpa only [Nat.choose_one_right,pow_one] using monomial_elevation hn v

theorem polynomial_lower {n : ℕ} {a : ℕ → ℝ} {δ v : ℝ}
    (ha : ∀ j ≤ n, δ ≤ a j) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    δ ≤ polynomial n a v := by
  rw [← polynomial_const n δ v]
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (ha j (by simp only [mem_range] at hj; omega))
    (basis_nonneg hv hv' n j)

end Strichartz.GaussianMoments
