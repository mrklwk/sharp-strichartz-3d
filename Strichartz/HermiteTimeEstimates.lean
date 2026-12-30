module

public import Strichartz.HermiteTimeLimit
import all Strichartz.HermiteTimeLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Ground-state cancellation and diagonal upper bounds for arbitrary
L² inputs, with an arbitrary specified set of allowed Hermite modes. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem time_average_disjoint (P : ℝ[X]) (f g : LineH)
    (hfg : ∀ n, conj ((shifted ha c).repr f n)*(shifted ha c).repr g n = 0) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f g) = 0 := by
  have hl := time_average_diagonal_limit ha c P f g
  simp only [hfg,zero_mul,Finset.sum_const_zero] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

theorem time_average_ground_cross (P : ℝ[X]) (g : LineH)
    (hg : ⟪shifted ha c 0,g⟫_ℂ = 0) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t (shifted ha c 0) g) = 0 := by
  apply time_average_disjoint ha c P
  intro n
  by_cases hn : n=0
  · subst n
    simp only [HilbertBasis.repr_apply_apply,hg,mul_zero]
  · simp [HilbertBasis.repr_self,lp.single_apply,Ne.symm hn]

theorem evolved_form_quadratic (P : ℝ[X]) (a c : ℂ) (t : ℝ) (f : LineH) :
    evolvedForm P a c t f f =
      (↑(∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2):ℂ) := by
  rw [evolved_form_integral,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
  ring

include ha in
theorem real_time_integrable (P : ℝ[X]) (f : LineH) :
    Integrable (fun t : ℝ => OscTime.μ a t*
      (∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2)) := by
  simpa only [evolved_form_quadratic,← Complex.ofReal_mul,RCLike.re_eq_complex_re,
    Complex.ofReal_re] using
    (time_form_integrable ha c P f f).re

theorem time_average_supported_bound (P : ℝ[X]) (C : ℝ) (K : Set ℕ) (f : LineH)
    (hf : ∀ n, n ∉ K → (shifted ha c).repr f n = 0)
    (hP : ∀ n ∈ K, (polynomialMatrix P n n).re ≤ C) :
    (∫ t : ℝ, OscTime.μ a t*(∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2)) ≤ C*‖f‖^2 := by
  have hl := (Complex.continuous_re.tendsto _).comp (time_average_diagonal_limit ha c P f f)
  have hr := ((hermite_partial_tendsto ha c f).norm.pow 2).const_mul C
  have hb (N : ℕ) :
      (∑ n ∈ range N, conj ((shifted ha c).repr f n)*(shifted ha c).repr f n*
        polynomialMatrix P n n).re ≤ C*‖hermitePartial ha c N f‖^2 := by
    rw [hermitePartial,shifted_vector_norm,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hk : n ∈ K
    · rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hP n hk) (sq_nonneg _)
    · simp [hf n hk]
  have h := le_of_tendsto_of_tendsto' hl hr hb
  have he : (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f f) =
      (↑(∫ t : ℝ, OscTime.μ a t*(∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2)):ℂ) := by
    simp only [evolved_form_quadratic,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [he,Complex.ofReal_re] at h
  exact h

theorem time_average_basis (P : ℝ[X]) (n : ℕ) :
    (∫ t : ℝ, OscTime.μ a t*(∫ x : ℝ,
      movingWeight P a c t x*‖lineFlow t (shifted ha c n) x‖^2)) =
      (polynomialMatrix P n n).re := by
  have h := time_form_entry ha c P n n
  simp only [evolved_form_quadratic,← Complex.ofReal_mul,integral_complex_ofReal] at h
  exact congrArg Complex.re h

/-- For the time average, the entire L² operator estimate is equivalent
to scalar diagonal bounds on the allowed modes. -/
theorem time_average_supported_iff (P : ℝ[X]) (C : ℝ) (K : Set ℕ) :
    (∀ f : LineH, (∀ n, n ∉ K → (shifted ha c).repr f n = 0) →
      (∫ t : ℝ, OscTime.μ a t*(∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2)) ≤ C*‖f‖^2) ↔
    (∀ n ∈ K, (polynomialMatrix P n n).re ≤ C) := by
  constructor
  · intro h n hn
    have hf : ∀ m, m ∉ K → (shifted ha c).repr (shifted ha c n) m = 0 := by
      intro m hm
      have hmn : m ≠ n := by rintro rfl; exact hm hn
      simp [HilbertBasis.repr_self,lp.single_apply,Ne.symm hmn]
    have hb := h (shifted ha c n) hf
    simpa only [time_average_basis,(shifted ha c).orthonormal.norm_eq_one,one_pow,mul_one] using hb
  · intro h f hf
    exact time_average_supported_bound ha c P C K f hf h

end Strichartz.Free.Gauss.Line.Fock.Basis
