module

public import Strichartz.MultiplierTimeBound
import all Strichartz.MultiplierTimeBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The averaged multiplier retains the full gain from the mass in
Hermite degrees at least three. No finite-degree cutoff is assumed. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

include ha in
theorem real_diagonal_partial_limit (P : ℝ[X]) (f : LineH) :
    Tendsto (fun N => ∑ n ∈ range N,
      ‖(shifted ha c).repr f n‖^2*(polynomialMatrix P n n).re) atTop
      (𝓝 (∫ t : ℝ, Free.Gauss.OscTime.μ a t*
        (∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2))) := by
  have h := (Complex.continuous_re.tendsto _).comp (time_average_diagonal_limit ha c P f f)
  have he : (∫ t : ℝ, (Free.Gauss.OscTime.μ a t:ℂ)*evolvedForm P a c t f f) =
      (↑(∫ t : ℝ, Free.Gauss.OscTime.μ a t*
        (∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2)):ℂ) := by
    simp only [evolved_form_quadratic,← Complex.ofReal_mul,integral_complex_ofReal]
  simpa only [Function.comp_def,Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.re_ofReal_mul,he,Complex.ofReal_re] using h

def parityDiagonal (n : ℕ) : ℝ :=
  if Even n then (polynomialMatrix evenPolynomial n n).re else
    (polynomialMatrix oddPolynomial n n).re

theorem parity_diagonal_required (n : ℕ) (hn : 1 ≤ n) :
    parityDiagonal n ≤ 271/1000 := by
  unfold parityDiagonal
  split_ifs with he
  · exact even_diagonal_required n he hn
  · exact odd_diagonal_required n hn

theorem parity_diagonal_high (n : ℕ) (hn : 3 ≤ n) :
    parityDiagonal n ≤ 201/1000 := by
  unfold parityDiagonal
  split_ifs with he
  · exact even_diagonal_high_required n he hn
  · exact odd_diagonal_high_required n hn

theorem multiplier_diagonal_partial_limit (f : LineH) :
    Tendsto (fun N => ∑ n ∈ range N,
      ‖(shifted ha c).repr f n‖^2*parityDiagonal n) atTop
      (𝓝 (∫ t : ℝ, multiplierEnergy ha c f t)) := by
  have he := real_diagonal_partial_limit ha c evenPolynomial (hermiteSelect ha c evenModes f)
  have ho := real_diagonal_partial_limit ha c oddPolynomial (hermiteSelect ha c evenModesᶜ f)
  have h := he.add ho
  have hsum (N : ℕ) :
      (∑ n ∈ range N, ‖(shifted ha c).repr (hermiteSelect ha c evenModes f) n‖^2*
        (polynomialMatrix evenPolynomial n n).re)+
      (∑ n ∈ range N, ‖(shifted ha c).repr (hermiteSelect ha c evenModesᶜ f) n‖^2*
        (polynomialMatrix oddPolynomial n n).re) =
      ∑ n ∈ range N, ‖(shifted ha c).repr f n‖^2*parityDiagonal n := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    simp only [hermite_select_repr]
    by_cases he : Even n <;> simp [evenModes,Set.indicator,he,parityDiagonal]
  have hint : (∫ t : ℝ, multiplierEnergy ha c f t) =
      (∫ t : ℝ, Free.Gauss.OscTime.μ a t*
        (∫ x : ℝ, movingWeight evenPolynomial a c t x*‖lineFlow t (hermiteSelect ha c evenModes f) x‖^2))+
      (∫ t : ℝ, Free.Gauss.OscTime.μ a t*
        (∫ x : ℝ, movingWeight oddPolynomial a c t x*‖lineFlow t (hermiteSelect ha c evenModesᶜ f) x‖^2)) := by
    simp only [multiplierEnergy,movingWeight,even_polynomial_eval,odd_polynomial_eval]
    exact integral_add (even_time_integrable ha c _) (odd_time_integrable ha c _)
  simpa only [hsum,← hint] using h

def highModes : Set ℕ := {n | 3 ≤ n}

theorem multiplier_time_refined (f : LineH) (hf : ⟪unitPacket ha c,f⟫_ℂ=0) :
    (∫ t : ℝ, multiplierEnergy ha c f t) ≤
      (271/1000:ℝ)*‖f‖^2-(7/100:ℝ)*‖hermiteSelect ha c highModes f‖^2 := by
  have hf₀ : (shifted ha c).repr f 0=0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hf
  have hl := multiplier_diagonal_partial_limit ha c f
  have hr' := (((hermite_partial_tendsto ha c f).norm.pow 2).const_mul (271/1000:ℝ)).sub
    (((hermite_partial_tendsto ha c (hermiteSelect ha c highModes f)).norm.pow 2).const_mul (7/100:ℝ))
  apply le_of_tendsto_of_tendsto' hl hr'
  intro N
  simp only [hermitePartial,shifted_vector_norm,hermite_select_repr,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  by_cases hn₀ : n=0
  · subst n
    simp [hf₀,highModes,Set.indicator]
  have hn₁ : 1 ≤ n := by omega
  by_cases hn₃ : 3 ≤ n
  · have h := mul_le_mul_of_nonneg_left (parity_diagonal_high n hn₃)
      (sq_nonneg ‖(shifted ha c).repr f n‖)
    simp only [highModes,Set.indicator,Set.mem_setOf_eq,hn₃,ite_true]
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left (parity_diagonal_required n hn₁)
      (sq_nonneg ‖(shifted ha c).repr f n‖)
    simpa only [highModes,Set.indicator,Set.mem_setOf_eq,hn₃,ite_false,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,sub_zero,mul_comm] using h

end Strichartz.Schmidt.Replace
