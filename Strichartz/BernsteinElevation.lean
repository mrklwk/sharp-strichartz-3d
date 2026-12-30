module

public import Strichartz.GaussianSchur
import all Strichartz.GaussianSchur

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact degree elevation through reproduction of monomials. -/
noncomputable section
open Finset
namespace Strichartz.GaussianMoments

theorem basis_choose_identity {n k j : ℕ} (hk : k ≤ n) (hj : k ≤ j) (v : ℝ) :
    basis n j v*((j.choose k:ℝ)/(n.choose k:ℝ)) = v^k*basis (n-k) (j-k) v := by
  have hn : (n.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  by_cases hj' : j ≤ n
  · have hc : (n.choose j:ℝ)*(j.choose k:ℝ) =
        (n.choose k:ℝ)*((n-k).choose (j-k):ℝ) := by
      exact_mod_cast Nat.choose_mul hj
    unfold basis
    rw [show n-k-(j-k) = n-j by omega]
    have hp : v^j = v^k*v^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj]
    rw [hp]
    field_simp
    linear_combination v^k*v^(j-k)*(1-v)^(n-j)*hc
  · have h₁ : n < j := Nat.lt_of_not_ge hj'
    have h₂ : n-k < j-k := by omega
    simp [basis,Nat.choose_eq_zero_of_lt h₁,Nat.choose_eq_zero_of_lt h₂]

/-- Every monomial of degree at most n has these exact Bernstein coefficients. -/
theorem monomial_elevation {n k : ℕ} (hk : k ≤ n) (v : ℝ) :
    polynomial n (fun j => (j.choose k:ℝ)/(n.choose k:ℝ)) v = v^k := by
  unfold polynomial
  rw [show n+1 = k+(n-k+1) by omega,sum_range_add]
  have hz : (∑ j ∈ range k, basis n j v*((j.choose k:ℝ)/(n.choose k:ℝ))) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  rw [hz,zero_add]
  calc
    _ = ∑ j ∈ range (n-k+1), v^k*basis (n-k) j v := by
      apply sum_congr rfl
      intro j hj
      simpa using basis_choose_identity hk (Nat.le_add_right k j) v
    _ = v^k * ∑ j ∈ range (n-k+1), basis (n-k) j v := by rw [mul_sum]
    _ = v^k := by rw [basis_sum,mul_one]

/-- Degree elevation of an arbitrary polynomial with a finite monomial expansion. -/
theorem polynomial_elevation (n d : ℕ) (a : ℕ → ℝ) (hd : d ≤ n) (v : ℝ) :
    polynomial n (fun j => ∑ k ∈ range (d+1), a k*(j.choose k:ℝ)/(n.choose k:ℝ)) v =
      ∑ k ∈ range (d+1), a k*v^k := by
  unfold polynomial
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hd
  calc
    _ = a k * polynomial n (fun j => (j.choose k:ℝ)/(n.choose k:ℝ)) v := by
      unfold polynomial
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ = a k*v^k := by rw [monomial_elevation hk']

end Strichartz.GaussianMoments
