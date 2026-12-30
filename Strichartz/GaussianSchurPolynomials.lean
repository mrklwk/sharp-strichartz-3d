module

public import Strichartz.GaussianSchurCoefficientChecks
import all Strichartz.GaussianSchurCoefficientChecks

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The checked integer coefficients represent the original multiplier
polynomials throughout the full interval, not just at sampled values. -/
noncomputable section
open Finset Polynomial
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

theorem even_coefficient_real (j : ℕ) (hj : j ≤ 512) :
    (m j:ℝ)/coefficientDenominator =
      ∑ k ∈ range 10, (evenCoefficient k:ℝ)*(j.choose k:ℝ)/(Nat.choose 512 k:ℝ) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (coefficient_rational j hj).1
  simp only [elevatedRational,fast_choose_eq] at h
  push_cast at h
  exact h

theorem correction_coefficient_real (j : ℕ) (hj : j ≤ 512) :
    (c j:ℝ)/coefficientDenominator =
      ∑ k ∈ range 10, (correctionCoefficient k:ℝ)*(j.choose k:ℝ)/(Nat.choose 512 k:ℝ) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (coefficient_rational j hj).2
  simp only [elevatedRational,fast_choose_eq] at h
  push_cast at h
  exact h

set_option maxHeartbeats 2000000 in
theorem even_monomial_expansion (v : ℝ) :
    evenMultiplier v = ∑ k ∈ range 10, (evenCoefficient k:ℝ)*v^k := by
  norm_num [evenMultiplier,evenCoefficient,Finset.sum_range_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem correction_monomial_expansion (v : ℝ) :
    correction v = ∑ k ∈ range 10, (correctionCoefficient k:ℝ)*v^k := by
  norm_num [correction,correctionCoefficient,Finset.sum_range_succ]
  ring

theorem even_bernstein_identity (v : ℝ) :
    evenMultiplier v = polynomial 512 (fun j => (m j:ℝ)/coefficientDenominator) v := by
  rw [even_monomial_expansion]
  rw [← polynomial_elevation 512 9 (fun k => (evenCoefficient k:ℝ)) (by norm_num)]
  unfold polynomial
  apply sum_congr rfl
  intro j hj
  exact congrArg (fun r : ℝ => basis 512 j v*r)
    (even_coefficient_real j (Nat.le_of_lt_succ (mem_range.mp hj))).symm

theorem correction_bernstein_identity (v : ℝ) :
    correction v = polynomial 512 (fun j => (c j:ℝ)/coefficientDenominator) v := by
  rw [correction_monomial_expansion]
  rw [← polynomial_elevation 512 9 (fun k => (correctionCoefficient k:ℝ)) (by norm_num)]
  unfold polynomial
  apply sum_congr rfl
  intro j hj
  exact congrArg (fun r : ℝ => basis 512 j v*r)
    (correction_coefficient_real j (Nat.le_of_lt_succ (mem_range.mp hj))).symm

end Strichartz.GaussianMoments.SchurTree
