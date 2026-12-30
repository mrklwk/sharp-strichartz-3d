module

public import Strichartz.OddMultiplierDiagonal
import all Strichartz.OddMultiplierDiagonal
public import Strichartz.HermiteTimeEstimates
import all Strichartz.HermiteTimeEstimates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The uniform odd-multiplier estimates for the actual evolution of
arbitrary L² data, including the exact constants requested by the
replacement argument. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

include ha in
theorem odd_time_integrable (f : LineH) :
    Integrable (fun t : ℝ => Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) := by
  simpa only [movingWeight,odd_polynomial_eval] using real_time_integrable ha c oddPolynomial f

theorem odd_time_bound (f : LineH) (hf : ⟪unitPacket ha c,f⟫_ℂ = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (111/500:ℝ)*‖f‖^2 := by
  have h := time_average_supported_bound ha c oddPolynomial (111/500) {n | 1 ≤ n} f
    (by
      intro n hn
      have hz : n=0 := by simp only [Set.mem_setOf_eq] at hn; omega
      subst n
      simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hf)
    (fun n hn => odd_diagonal_nonzero n hn)
  simpa only [movingWeight,odd_polynomial_eval] using h

theorem odd_time_high_bound (f : LineH)
    (hf : ∀ n, n < 3 → (shifted ha c).repr f n = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (259/1500:ℝ)*‖f‖^2 := by
  have h := time_average_supported_bound ha c oddPolynomial (259/1500) {n | 3 ≤ n} f
    (by intro n hn; exact hf n (by simpa only [Set.mem_setOf_eq,not_le] using hn))
    (fun n hn => odd_diagonal_high n hn)
  simpa only [movingWeight,odd_polynomial_eval] using h

theorem odd_time_required (f : LineH) (hf : ⟪unitPacket ha c,f⟫_ℂ = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (271/1000:ℝ)*‖f‖^2 := by
  exact (odd_time_bound ha c f hf).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (111/500:ℝ) ≤ 271/1000) (sq_nonneg _))

theorem odd_time_high_required (f : LineH)
    (hf : ∀ n, n < 3 → (shifted ha c).repr f n = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (201/1000:ℝ)*‖f‖^2 := by
  exact (odd_time_high_bound ha c f hf).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (259/1500:ℝ) ≤ 201/1000) (sq_nonneg _))

end Strichartz.Schmidt.Replace
