module

public import Strichartz.EvenMultiplierDiagonalFormula
import all Strichartz.EvenMultiplierDiagonalFormula
public import Strichartz.HermiteGaussianFactor
import all Strichartz.HermiteGaussianFactor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact low-degree even-multiplier inequalities. Square-root comparisons
are proved by squaring rational bounds. No numerical evaluator is used. -/
noncomputable section
open Real
namespace Strichartz.Schmidt.Replace
open Free.Gauss.Line.Fock.Basis

private theorem radical_1 :
    (7745966692/10000000000:ℝ) ≤ 1/√(5/3) ∧ 1/√(5/3) ≤ (7745966693/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_2 :
    (6546536707/10000000000:ℝ) ≤ 1/√(7/3) ∧ 1/√(7/3) ≤ (6546536708/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_3 :
    (5773502691/10000000000:ℝ) ≤ 1/√3 ∧ 1/√3 ≤ (5773502692/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_4 :
    (5222329678/10000000000:ℝ) ≤ 1/√(11/3) ∧ 1/√(11/3) ≤ (5222329679/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_5 :
    (4803844614/10000000000:ℝ) ≤ 1/√(13/3) ∧ 1/√(13/3) ≤ (4803844615/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_6 :
    (4472135954/10000000000:ℝ) ≤ 1/√5 ∧ 1/√5 ≤ (4472135955/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_7 :
    (4200840252/10000000000:ℝ) ≤ 1/√(17/3) ∧ 1/√(17/3) ≤ (4200840253/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_8 :
    (3973597071/10000000000:ℝ) ≤ 1/√(19/3) ∧ 1/√(19/3) ≤ (3973597072/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

private theorem radical_9 :
    (3779644730/10000000000:ℝ) ≤ 1/√7 ∧ 1/√7 ≤ (3779644731/10000000000:ℝ) := by
  apply inverse_sqrt_bounds <;> norm_num

set_option maxHeartbeats 2000000 in
theorem even_diagonal_2 : (polynomialMatrix evenPolynomial 2 2).re ≤ (271/1000:ℝ) := by
  rw [even_diagonal_formula]
  simp only [gaussian_diagonal_factor (by norm_num : (0:ℝ) < 1),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (5/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (7/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 3),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (11/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (13/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 5),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (17/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (19/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 7)]
  norm_num only [gaussianFactor,Real.sqrt_one]
  have h1 := radical_1.2
  have h2 := radical_2.2
  have h3 := radical_3.1
  have h4 := radical_4.2
  have h5 := radical_5.1
  have h6 := radical_6.2
  have h7 := radical_7.1
  have h8 := radical_8.2
  have h9 := radical_9.1
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9]

set_option maxHeartbeats 2000000 in
theorem even_diagonal_4 : (polynomialMatrix evenPolynomial 4 4).re ≤ (201/1000:ℝ) := by
  rw [even_diagonal_formula]
  simp only [gaussian_diagonal_factor (by norm_num : (0:ℝ) < 1),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (5/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (7/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 3),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (11/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (13/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 5),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (17/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (19/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 7)]
  norm_num only [gaussianFactor,Real.sqrt_one]
  have h1 := radical_1.2
  have h2 := radical_2.2
  have h3 := radical_3.1
  have h4 := radical_4.2
  have h5 := radical_5.1
  have h6 := radical_6.2
  have h7 := radical_7.1
  have h8 := radical_8.2
  have h9 := radical_9.1
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9]

set_option maxHeartbeats 2000000 in
theorem even_diagonal_6 : (polynomialMatrix evenPolynomial 6 6).re ≤ (201/1000:ℝ) := by
  rw [even_diagonal_formula]
  simp only [gaussian_diagonal_factor (by norm_num : (0:ℝ) < 1),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (5/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (7/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 3),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (11/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (13/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 5),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (17/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < (19/3)),
    gaussian_diagonal_factor (by norm_num : (0:ℝ) < 7)]
  norm_num only [gaussianFactor,Real.sqrt_one]
  have h1 := radical_1.2
  have h2 := radical_2.2
  have h3 := radical_3.1
  have h4 := radical_4.2
  have h5 := radical_5.1
  have h6 := radical_6.2
  have h7 := radical_7.1
  have h8 := radical_8.2
  have h9 := radical_9.1
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9]

end Strichartz.Schmidt.Replace
