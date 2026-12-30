module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.Polynomial.Bernstein
import all Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring

import all Init.Data.Nat.Fold

@[expose] public section

/-! Exact Gaussian moments for the global Bernstein multiplier certificate.
The weights are finite sums of square roots of rational numbers. -/
noncomputable section
open Real MeasureTheory Finset
namespace Strichartz.GaussianMoments

def density (x : ℝ) := exp (-x^2) / √π
def coordinate (x : ℝ) := exp (-(2/3:ℝ)*x^2)
def average (f : ℝ → ℝ) := ∫ x : ℝ, density x * f x

theorem coordinate_pos (x : ℝ) : 0 < coordinate x := exp_pos _
theorem coordinate_le_one (x : ℝ) : coordinate x ≤ 1 := by
  apply exp_le_one_iff.mpr
  nlinarith only [sq_nonneg x]

theorem density_pos (x : ℝ) : 0 < density x :=
  div_pos (exp_pos _) (sqrt_pos.mpr pi_pos)

theorem monomial_identity (n : ℕ) (x : ℝ) :
    density x * coordinate x^n = exp (-(1+2*(n:ℝ)/3)*x^2) / √π := by
  unfold density coordinate
  rw [← exp_natCast_mul,div_mul_eq_mul_div,← exp_add]
  congr 2
  ring

theorem monomial_integrable (n : ℕ) : Integrable (fun x => density x * coordinate x^n) := by
  simp_rw [monomial_identity]
  exact (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < 1+2*(n:ℝ)/3)).div_const _

theorem monomial_average (n : ℕ) :
    average (fun x => coordinate x^n) = √(3/(3+2*(n:ℝ))) := by
  unfold average
  simp_rw [monomial_identity]
  rw [integral_div,integral_gaussian,← sqrt_div (div_nonneg pi_pos.le (by positivity))]
  congr 1
  field_simp

theorem average_one : average (fun _ => 1) = 1 := by
  simpa using monomial_average 0

def basis (n j : ℕ) (v : ℝ) := (n.choose j:ℝ)*v^j*(1-v)^(n-j)

theorem basis_nonneg {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (n j : ℕ) :
    0 ≤ basis n j v := by
  unfold basis
  have : 0 ≤ 1-v := sub_nonneg.mpr hv'
  positivity

theorem basis_sum (n : ℕ) (v : ℝ) : ∑ j ∈ range (n+1), basis n j v = 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval v) (bernsteinPolynomial.sum ℝ n)
  simpa [Polynomial.eval_finsetSum,bernsteinPolynomial,basis] using h

theorem basis_expansion (n j : ℕ) (v : ℝ) :
    basis n j v = ∑ k ∈ range (n-j+1),
      ((n.choose j:ℝ)*( (n-j).choose k:ℝ)*(-1:ℝ)^k)*v^(j+k) := by
  unfold basis
  rw [sub_eq_add_neg,add_comm 1 (-v),add_pow]
  simp only [one_pow,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [neg_pow,pow_add]
  ring

theorem basis_integrable (n j : ℕ) :
    Integrable (fun x => density x * basis n j (coordinate x)) := by
  simp_rw [basis_expansion,Finset.mul_sum]
  apply integrable_finsetSum
  intro k hk
  convert (monomial_integrable (j+k)).const_mul
    ((n.choose j:ℝ)*((n-j).choose k:ℝ)*(-1:ℝ)^k) using 1
  funext x
  ring

/-- The exact integrated Bernstein weight. -/
def weight (n j : ℕ) := average (fun x => basis n j (coordinate x))

theorem weight_formula (n j : ℕ) :
    weight n j = ∑ k ∈ range (n-j+1),
      ((n.choose j:ℝ)*((n-j).choose k:ℝ)*(-1:ℝ)^k)*√(3/(3+2*(j+k:ℕ))) := by
  unfold weight average
  simp_rw [basis_expansion,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    have he (x : ℝ) : density x *
        (((n.choose j:ℝ)*((n-j).choose k:ℝ)*(-1:ℝ)^k)*coordinate x^(j+k)) =
        ((n.choose j:ℝ)*((n-j).choose k:ℝ)*(-1:ℝ)^k)*(density x*coordinate x^(j+k)) := by ring
    simp_rw [he]
    rw [integral_const_mul]
    exact congrArg _ (monomial_average (j+k))
  · intro k hk
    convert (monomial_integrable (j+k)).const_mul
      ((n.choose j:ℝ)*((n-j).choose k:ℝ)*(-1:ℝ)^k) using 1
    funext x
    ring

theorem weight_nonneg (n j : ℕ) : 0 ≤ weight n j := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (density_pos x).le
    (basis_nonneg (coordinate_pos x).le (coordinate_le_one x) n j)

theorem weight_sum (n : ℕ) : ∑ j ∈ range (n+1), weight n j = 1 := by
  unfold weight average
  rw [← integral_finsetSum _ (fun j _ => basis_integrable n j)]
  simp_rw [← Finset.mul_sum,basis_sum,mul_one]
  simpa [average] using average_one

end Strichartz.GaussianMoments
