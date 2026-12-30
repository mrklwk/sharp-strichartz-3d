module

public import Strichartz.GaussianSchurTermBound
import all Strichartz.GaussianSchurTermBound
public import Strichartz.GaussianSchurEndpoints
import all Strichartz.GaussianSchurEndpoints

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete finite inequality, interpreted over the real numbers. -/
noncomputable section
set_option maxRecDepth 4096
open Finset Real
namespace Strichartz.GaussianMoments.SchurTree
open Strichartz.Schmidt.Replace

theorem fold_sum (a : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s j => s+a j) 0 = ∑ j ∈ range n,a j := by
  induction n with
  | zero => simp
  | succ n hn => simp [List.range_succ,List.foldl_append,sum_range_succ,hn]

theorem endpoint_term (i j : ℕ) (hi : i ≤ 600) (hj : j ≤ 512) :
    termCheck i j (roundedTerm i j) = true := by
  have h := all_endpoints i hi
  unfold roundedEndpoint endpointCheck at h
  rw [Bool.and_eq_true] at h
  have ht := h.1
  exact List.all_eq_true.mp ht j (List.mem_range.mpr (by omega))

theorem endpoint_sum_bound (i : ℕ) (hi : i ≤ 600) :
    (((kappaFloor+1:ℕ):ℝ)/constantScale)*
      (((sqrtFloor+1:ℕ):ℝ)/constantScale)*(sample i)^2+
      (∑ j ∈ range 513,(roundedTerm i j:ℝ)/quotientScale) < A*lowerMass i+B := by
  have h := all_endpoints i hi
  unfold roundedEndpoint endpointCheck at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := h.2
  rw [fold_sum] at ht
  have hr :
      (((kappaFloor+1)*(sqrtFloor+1):ℕ):ℝ)*(i:ℝ)^2*leftScale+
        ((∑ j ∈ range 513,roundedTerm i j:ℕ):ℝ)*totalScale <
      74841*(4*(i:ℝ)^3-3*i-3)*rightScale+30930*baseScale := by
    exact_mod_cast ht
  have hr' := div_lt_div_of_pos_right hr
    (by norm_num [comparisonDenominator] : (0:ℝ) < comparisonDenominator)
  rw [← sum_div,← Nat.cast_sum]
  convert hr' using 1 <;>
    (try simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]) <;>
    simp only [lowerMass,sample,A,B] <;>
    norm_num only [constantScale,quotientScale,comparisonDenominator,leftScale,
      totalScale,rightScale,baseScale,Nat.cast_ofNat,Nat.cast_pow] <;> ring

theorem endpoint_finite_bound (i : ℕ) (hi : i ≤ 600) :
    kappa*√(3/5:ℝ)*(sample i)^2+
      (∑ j ∈ range 513,weight 512 j*(numeratorCoefficient i j)^2/
        denominatorCoefficient i j) ≤ A*lowerMass i+B := by
  have hg := mul_le_mul kappa_bounds.2 sqrt_three_fifths_bounds.2
    (sqrt_nonneg _) (by positivity)
  have hg' := mul_le_mul_of_nonneg_right hg (sq_nonneg (sample i))
  have hsum :
      (∑ j ∈ range 513,weight 512 j*(numeratorCoefficient i j)^2/
        denominatorCoefficient i j) ≤
      ∑ j ∈ range 513,(roundedTerm i j:ℝ)/quotientScale := by
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ 512 := by simp only [mem_range] at hj; omega
    exact checked_term_bound hj' (endpoint_term i j hi hj')
  exact (add_le_add hg' hsum).trans (endpoint_sum_bound i hi).le

end Strichartz.GaussianMoments.SchurTree
