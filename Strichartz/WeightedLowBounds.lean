module

public import Strichartz.WeightedLowCert00
import all Strichartz.WeightedLowCert00
public import Strichartz.WeightedLowCert01
import all Strichartz.WeightedLowCert01
public import Strichartz.WeightedLowCert02
import all Strichartz.WeightedLowCert02
public import Strichartz.WeightedLowCert03
import all Strichartz.WeightedLowCert03
public import Strichartz.WeightedLowCert04
import all Strichartz.WeightedLowCert04
public import Strichartz.WeightedLowCert05
import all Strichartz.WeightedLowCert05
public import Strichartz.WeightedLowCert06
import all Strichartz.WeightedLowCert06
public import Strichartz.WeightedLowCert07
import all Strichartz.WeightedLowCert07
public import Strichartz.WeightedLowCert08
import all Strichartz.WeightedLowCert08
public import Strichartz.WeightedLowCert09
import all Strichartz.WeightedLowCert09
public import Strichartz.WeightedLowCert10
import all Strichartz.WeightedLowCert10

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Certified row and quadratic-form bounds for every low tensor block. -/
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace Strichartz.Projection.Schur.WeightedLow
set_option maxHeartbeats 1000000

theorem certificate {H l : ℕ} (h : H+l ≤ 10) : Certificate H l := by
  have hH : H ≤ 10 := by omega
  interval_cases H
  · have hl : l ≤ 10 := by omega
    interval_cases l
    · exact certificate_0_0
    · exact certificate_0_1
    · exact certificate_0_2
    · exact certificate_0_3
    · exact certificate_0_4
    · exact certificate_0_5
    · exact certificate_0_6
    · exact certificate_0_7
    · exact certificate_0_8
    · exact certificate_0_9
    · exact certificate_0_10
  · have hl : l ≤ 9 := by omega
    interval_cases l
    · exact certificate_1_0
    · exact certificate_1_1
    · exact certificate_1_2
    · exact certificate_1_3
    · exact certificate_1_4
    · exact certificate_1_5
    · exact certificate_1_6
    · exact certificate_1_7
    · exact certificate_1_8
    · exact certificate_1_9
  · have hl : l ≤ 8 := by omega
    interval_cases l
    · exact certificate_2_0
    · exact certificate_2_1
    · exact certificate_2_2
    · exact certificate_2_3
    · exact certificate_2_4
    · exact certificate_2_5
    · exact certificate_2_6
    · exact certificate_2_7
    · exact certificate_2_8
  · have hl : l ≤ 7 := by omega
    interval_cases l
    · exact certificate_3_0
    · exact certificate_3_1
    · exact certificate_3_2
    · exact certificate_3_3
    · exact certificate_3_4
    · exact certificate_3_5
    · exact certificate_3_6
    · exact certificate_3_7
  · have hl : l ≤ 6 := by omega
    interval_cases l
    · exact certificate_4_0
    · exact certificate_4_1
    · exact certificate_4_2
    · exact certificate_4_3
    · exact certificate_4_4
    · exact certificate_4_5
    · exact certificate_4_6
  · have hl : l ≤ 5 := by omega
    interval_cases l
    · exact certificate_5_0
    · exact certificate_5_1
    · exact certificate_5_2
    · exact certificate_5_3
    · exact certificate_5_4
    · exact certificate_5_5
  · have hl : l ≤ 4 := by omega
    interval_cases l
    · exact certificate_6_0
    · exact certificate_6_1
    · exact certificate_6_2
    · exact certificate_6_3
    · exact certificate_6_4
  · have hl : l ≤ 3 := by omega
    interval_cases l
    · exact certificate_7_0
    · exact certificate_7_1
    · exact certificate_7_2
    · exact certificate_7_3
  · have hl : l ≤ 2 := by omega
    interval_cases l
    · exact certificate_8_0
    · exact certificate_8_1
    · exact certificate_8_2
  · have hl : l ≤ 1 := by omega
    interval_cases l
    · exact certificate_9_0
    · exact certificate_9_1
  · have hl : l ≤ 0 := by omega
    interval_cases l
    · exact certificate_10_0

theorem row_le {H l i : ℕ} (h : H+l ≤ 10) (hi : i ∈ indices H l) :
    (∑ j ∈ indices H l, tensor H l i j) ≤ 28999/100000 := by
  have hc := certificate h
  calc
    _ ≤ ∑ j ∈ indices H l, (bound H l i j : ℝ)/100000 := by
      exact sum_le_sum fun j hj => tensor_le (by norm_num) (hc.1 i hi j hj)
    _ = ((∑ j ∈ indices H l, bound H l i j : ℕ) : ℝ)/100000 := by
      rw [←sum_div]
      norm_cast
    _ ≤ 28999/100000 := by
      gcongr
      exact_mod_cast hc.2 i hi

theorem row_lt {H l i : ℕ} (h : H+l ≤ 10) (hi : i ∈ indices H l) :
    (∑ j ∈ indices H l, tensor H l i j) < 29/100 :=
  (row_le h hi).trans_lt (by norm_num)

def tensorForm (H l : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ indices H l, ∑ j ∈ indices H l, tensor H l i j * (conj (a i)*a j).re

private def row (H l : ℕ) (a : ℕ → ℂ) (i j : ℕ) : ℝ :=
  tensor H l i j * ‖a i‖^2

private theorem point (H l : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    2 * (tensor H l i j * (conj (a i)*a j).re) ≤
      row H l a i j + row H l a j i := by
  have hn : (conj (a i)*a j).re ≤ ‖a i‖*‖a j‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (conj (a i)*a j)
  have ht := tensor_nonneg H l i j
  have hm := mul_le_mul_of_nonneg_left hn ht
  have hs := mul_nonneg ht (sq_nonneg (‖a i‖-‖a j‖))
  unfold row
  rw [tensor_comm H l j i]
  nlinarith

private theorem total {H l : ℕ} (h : H+l ≤ 10) (a : ℕ → ℂ)
    {i : ℕ} (hi : i ∈ indices H l) :
    (∑ j ∈ indices H l, row H l a i j) ≤ 29/100 * ‖a i‖^2 := by
  unfold row
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (row_lt h hi).le (sq_nonneg _)

theorem quadratic_bound {H l : ℕ} (h : H+l ≤ 10) (a : ℕ → ℂ) :
    tensorForm H l a ≤ 29/100 * ∑ i ∈ indices H l, ‖a i‖^2 := by
  have hp : 2*tensorForm H l a ≤
      ∑ i ∈ indices H l, ∑ j ∈ indices H l, (row H l a i j+row H l a j i) := by
    unfold tensorForm
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [mul_sum]
      exact sum_le_sum fun j hj => point H l a i j
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f := fun i j => row H l a j i)] at hp
  have hr := sum_le_sum (s := indices H l) (fun i hi => total h a hi)
  rw [←mul_sum] at hr
  linarith only [hp,hr]

theorem row_lt_total_degree {H l i : ℕ} (h : 2*H+2*l ≤ 20)
    (hi : i ∈ indices H l) :
    (∑ j ∈ indices H l, tensor H l i j) < 29/100 :=
  row_lt (by omega) hi

theorem quadratic_bound_total_degree {H l : ℕ} (h : 2*H+2*l ≤ 20)
    (a : ℕ → ℂ) :
    tensorForm H l a ≤ 29/100 * ∑ i ∈ indices H l, ‖a i‖^2 :=
  quadratic_bound (by omega) a

end Strichartz.Projection.Schur.WeightedLow
