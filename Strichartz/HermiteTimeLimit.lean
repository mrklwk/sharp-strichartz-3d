module

public import Strichartz.HermiteFiniteAverage
import all Strichartz.HermiteFiniteAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Mathlib.MeasureTheory.Integral.DominatedConvergence

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passage from finite Hermite expansions to arbitrary L² inputs in
the actual time-averaged multiplier. The integrable majorant is uniform
in the number of retained modes. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)
include ha

def hermitePartial (N : ℕ) (f : LineH) : LineH :=
  shiftedVector ha c (range N) ((shifted ha c).repr f)

theorem hermite_partial_tendsto (f : LineH) :
    Tendsto (fun N => hermitePartial ha c N f) atTop (𝓝 f) :=
  ((shifted ha c).hasSum_repr f).tendsto_sum_nat

theorem hermite_partial_bound (N : ℕ) (f : LineH) : ‖hermitePartial ha c N f‖ ≤ ‖f‖ := by
  have hb := (shifted ha c).orthonormal.sum_inner_products_le f (s:=range N)
  have he : ‖hermitePartial ha c N f‖^2 ≤ ‖f‖^2 := by
    rw [hermitePartial,shifted_vector_norm]
    simpa only [HilbertBasis.repr_apply_apply] using hb
  nlinarith [norm_nonneg (hermitePartial ha c N f),norm_nonneg f]

theorem partial_form_tendsto (P : ℝ[X]) (f g : LineH) (t : ℝ) :
    Tendsto (fun N => evolvedForm P a c t (hermitePartial ha c N f) (hermitePartial ha c N g))
      atTop (𝓝 (evolvedForm P a c t f g)) := by
  let L : LineH →L[ℂ] LineH := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : Tendsto (fun N => L (hermitePartial ha c N f)) atTop (𝓝 (L f)) :=
    (L.continuous.tendsto f).comp (hermite_partial_tendsto ha c f)
  have hG : Tendsto (fun N => L (hermitePartial ha c N g)) atTop (𝓝 (L g)) :=
    (L.continuous.tendsto g).comp (hermite_partial_tendsto ha c g)
  have hW := ((movingPolynomialAct P a c t).continuous.tendsto (L g)).comp hG
  exact hF.inner (𝕜:=ℂ) hW

theorem evolved_form_measurable (P : ℝ[X]) (f g : LineH) :
    AEStronglyMeasurable (fun t => evolvedForm P a c t f g) volume := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun N => (evolved_finite_continuous ha c P (range N)
      ((shifted ha c).repr f) ((shifted ha c).repr g)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (partial_form_tendsto ha c P f g)

theorem time_form_integrable (P : ℝ[X]) (f g : LineH) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*evolvedForm P a c t f g) := by
  apply ((OscTime.μ_integrable ha).mul_const (polynomialBound P*‖f‖*‖g‖)).mono'
  · exact (OscTime.μ_cont ha).measurable.complex_ofReal.aestronglyMeasurable.mul
      (evolved_form_measurable ha c P f g)
  · filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]
    exact mul_le_mul_of_nonneg_left (evolved_form_bound P a c t f g) (OscTime.μ_pos ha t).le

theorem time_average_partial_tendsto (P : ℝ[X]) (f g : LineH) :
    Tendsto (fun N => ∫ t : ℝ, (OscTime.μ a t:ℂ)*
      evolvedForm P a c t (hermitePartial ha c N f) (hermitePartial ha c N g)) atTop
      (𝓝 (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f g)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun t => OscTime.μ a t*(polynomialBound P*‖f‖*‖g‖))
  · intro N
    exact (time_form_finite_integrable ha c P (range N)
      ((shifted ha c).repr f) ((shifted ha c).repr g)).aestronglyMeasurable
  · exact (OscTime.μ_integrable ha).mul_const _
  · intro N
    filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le]
    apply mul_le_mul_of_nonneg_left _ (OscTime.μ_pos ha t).le
    refine (evolved_form_bound P a c t _ _).trans ?_
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (hermite_partial_bound ha c N f) (polynomialBound_pos P).le
    · exact hermite_partial_bound ha c N g
    · exact norm_nonneg _
    · exact mul_nonneg (polynomialBound_pos P).le (norm_nonneg f)
  · exact Filter.Eventually.of_forall fun t =>
      (partial_form_tendsto ha c P f g t).const_mul (OscTime.μ a t:ℂ)

theorem time_average_diagonal_limit (P : ℝ[X]) (f g : LineH) :
    Tendsto (fun N => ∑ n ∈ range N, conj ((shifted ha c).repr f n)*
      (shifted ha c).repr g n*polynomialMatrix P n n) atTop
      (𝓝 (∫ t : ℝ, (OscTime.μ a t:ℂ)*evolvedForm P a c t f g)) := by
  simpa only [hermitePartial,time_average_finite] using time_average_partial_tendsto ha c P f g

end Strichartz.Free.Gauss.Line.Fock.Basis
