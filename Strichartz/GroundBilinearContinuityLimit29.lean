module

public import Strichartz.GroundBilinearContinuity29
import all Strichartz.GroundBilinearContinuity29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two actual complex-square cancellations pass through bounded
L2 approximants without a series assumption on the limiting input. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit
set_option maxHeartbeats 1200000
variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem source_square_tendsto (f : ℕ → PlaneH) (g : PlaneH)
    (hfg : Tendsto f atTop (𝓝 g)) :
    ∀ᵐ t : ℝ ∂volume,Tendsto (fun n => sourceSquare ha c d (f n) t) atTop
      (𝓝 (sourceSquare ha c d g t)) := by
  have he : ∀ᵐ t : ℝ ∂volume,∀ n : ℕ,
      ‖sourceSquare ha c d (f n) t-sourceSquare ha c d g t‖≤
        (5/3:ℝ)*(‖f n‖+‖g‖)*‖f n-g‖ :=
    ae_all_iff.mpr (fun n => source_square_lipschitz ha c d (f n) g)
  filter_upwards [he] with t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := ((hfg.norm.add_const ‖g‖).const_mul (5/3:ℝ)).mul ((hfg.sub_const g).norm)
  have hz : Tendsto (fun n => (5/3:ℝ)*(‖f n‖+‖g‖)*‖f n-g‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using hh
  exact squeeze_zero (fun n => norm_nonneg _) ht hz

theorem source_square_power_integrable (g : PlaneH) (k : ℕ) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*(sourceSquare ha c d g t)^k) := by
  apply ((OscTime.μ_integrable ha).mul_const (((5/3:ℝ)*‖g‖^2)^k)).mono'
  · exact ((OscTime.μ_cont ha).measurable.complex_ofReal.mul
      ((source_square_measurable ha c d g).pow_const k)).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le,Complex.norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (source_square_bound ha c d g t) k) (OscTime.μ_pos ha t).le

theorem source_square_power_limit (f : ℕ → PlaneH) (g : PlaneH)
    (hfg : Tendsto f atTop (𝓝 g)) (M : ℝ) (hM : 0≤M) (hb : ∀ n,‖f n‖≤M)
    (k : ℕ) (hz : ∀ n,(∫ t : ℝ,(OscTime.μ a t:ℂ)*(sourceSquare ha c d (f n) t)^k)=0) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*(sourceSquare ha c d g t)^k)=0 := by
  apply OscTime.power_cancellation_of_bounded_limit ha
    (fun n t => sourceSquare ha c d (f n) t) (sourceSquare ha c d g) ((5/3:ℝ)*M^2) k
    (fun n => (source_square_measurable ha c d (f n)).aestronglyMeasurable) ?_
    (source_square_tendsto ha c d f g hfg) hz
  intro n
  exact .of_forall fun t => (source_square_bound ha c d (f n) t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) (by norm_num))

theorem time_integral_complex (f : ℝ → ℂ) :
    (∫ t,f t ∂timeLaw ha)=∫ t,(OscTime.μ a t:ℂ)*f t := by
  rw [timeLaw,integral_withDensity_eq_integral_toReal_smul
    (OscTime.μ_cont ha).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (OscTime.μ_pos ha _).le]
  apply integral_congr_ae
  filter_upwards with t
  exact Complex.real_smul

theorem source_square_cancellations_of_approx (f : ℕ → PlaneH) (g : PlaneH)
    (hfg : Tendsto f atTop (𝓝 g)) (M : ℝ) (hM : 0≤M) (hb : ∀ n,‖f n‖≤M)
    (hz1 : ∀ n,(∫ t : ℝ,(OscTime.μ a t:ℂ)*sourceSquare ha c d (f n) t)=0)
    (hz2 : ∀ n,(∫ t : ℝ,(OscTime.μ a t:ℂ)*(sourceSquare ha c d (f n) t)^2)=0) :
    (∫ t,sourceSquare ha c d g t ∂timeLaw ha)=0 ∧
    (∫ t,((sourceSquare ha c d g t)^2).re ∂timeLaw ha)=0 := by
  have h1 := source_square_power_limit ha c d f g hfg M hM hb 1 (by simpa only [pow_one] using hz1)
  have h2 := source_square_power_limit ha c d f g hfg M hM hb 2 hz2
  refine ⟨?_,?_⟩
  · simpa only [time_integral_complex,pow_one] using h1
  · rw [time_integral]
    have hi := source_square_power_integrable ha c d g 2
    have he := integral_re hi
    change (∫ t : ℝ,((OscTime.μ a t:ℂ)*(sourceSquare ha c d g t)^2).re)=
      (∫ t : ℝ,(OscTime.μ a t:ℂ)*(sourceSquare ha c d g t)^2).re at he
    rw [h2,Complex.zero_re] at he
    simpa only [Complex.re_ofReal_mul] using he

end Strichartz.LineVariation.GaussianRatio
