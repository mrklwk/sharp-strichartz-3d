module

public import Strichartz.EvenMultiplierDiagonal
import all Strichartz.EvenMultiplierDiagonal
public import Strichartz.HermiteTimeEstimates
import all Strichartz.HermiteTimeEstimates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The even-multiplier estimates for the actual evolution, with no
finite-expansion assumption. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

include ha in
theorem even_time_integrable (f : LineH) :
    Integrable (fun t : ℝ => Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, evenMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) := by
  simpa only [movingWeight,even_polynomial_eval] using real_time_integrable ha c evenPolynomial f

theorem even_time_required (f : LineH)
    (he : ∀ n, ¬Even n → (shifted ha c).repr f n = 0)
    (hf : ⟪unitPacket ha c,f⟫_ℂ = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, evenMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (271/1000:ℝ)*‖f‖^2 := by
  have h := time_average_supported_bound ha c evenPolynomial (271/1000) {n | Even n ∧ 1 ≤ n} f
    (by
      intro n hn
      by_cases hn0 : n=0
      · subst n
        simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hf
      · exact he n (fun h => hn ⟨h,by omega⟩))
    (fun n hn => even_diagonal_required n hn.1 hn.2)
  simpa only [movingWeight,even_polynomial_eval] using h

theorem even_time_high_required (f : LineH)
    (he : ∀ n, ¬Even n → (shifted ha c).repr f n = 0)
    (hf : ∀ n, n < 3 → (shifted ha c).repr f n = 0) :
    (∫ t : ℝ, Free.Gauss.OscTime.μ a t *
      (∫ x : ℝ, evenMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t f x‖^2)) ≤
      (201/1000:ℝ)*‖f‖^2 := by
  have h := time_average_supported_bound ha c evenPolynomial (201/1000) {n | Even n ∧ 3 ≤ n} f
    (by
      intro n hn
      by_cases hn3 : n < 3
      · exact hf n hn3
      · exact he n (fun h => hn ⟨h,by omega⟩))
    (fun n hn => even_diagonal_high_required n hn.1 hn.2)
  simpa only [movingWeight,even_polynomial_eval] using h

end Strichartz.Schmidt.Replace
