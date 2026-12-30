module

public import Strichartz.MultiplierCorrectionReal
import all Strichartz.MultiplierCorrectionReal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete multiplier integrated in time, permitting an arbitrary
nonnegative measurable mass parameter with finite weighted mean. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def weightedMultiplier (X : ℝ → ℝ) (z : ℂ) (b : LineH) (t : ℝ) : ℝ :=
  Free.Gauss.OscTime.μ a t*(kappa*(X t)^(2/3:ℝ)*
    (evolvedForm Polynomial.X a c t (z • unitPacket ha c+b) (z • unitPacket ha c+b)).re)

theorem weighted_multiplier_nonneg (X : ℝ → ℝ) (hX : ∀ t,0 ≤ X t)
    (z : ℂ) (b : LineH) (t : ℝ) : 0 ≤ weightedMultiplier ha c X z b t := by
  unfold weightedMultiplier
  rw [evolved_form_quadratic]
  simp only [Complex.ofReal_re,movingWeight,eval_X]
  have hp : 0 ≤ ∫ x : ℝ, coordinate (nu a t*(x-center a c t))*
      ‖lineFlow t (z • unitPacket ha c+b) x‖^2 :=
    integral_nonneg (fun x => mul_nonneg (coordinate_pos _).le (sq_nonneg _))
  exact mul_nonneg (Free.Gauss.OscTime.μ_pos ha t).le
    (mul_nonneg (mul_nonneg kappa_pos.le (Real.rpow_nonneg (hX t) _)) hp)

theorem weighted_multiplier_bound {X : ℝ → ℝ} (hm : Measurable X)
    (hX : ∀ t,0 ≤ X t) (hi : Integrable (fun t => Free.Gauss.OscTime.μ a t*X t))
    (z : ℂ) (b : LineH) (hb : ⟪unitPacket ha c,b⟫_ℂ=0)
    {C : ℝ} (hC : (∫ t : ℝ, multiplierEnergy ha c b t) ≤ C*‖b‖^2) :
    Integrable (weightedMultiplier ha c X z b) ∧
    (∫ t : ℝ, weightedMultiplier ha c X z b t) ≤
      (A*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+B)*‖z‖^2+
      (E*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+C)*‖b‖^2 := by
  let D := A*‖z‖^2+E*‖b‖^2
  let R₁ := fun t => D*(Free.Gauss.OscTime.μ a t*X t)
  let R₂ := fun t => (B*‖z‖^2)*Free.Gauss.OscTime.μ a t
  let R₃ := multiplierEnergy ha c b
  let R₄ := fun t => 2*(Free.Gauss.OscTime.μ a t*
    (evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b).re)
  have hi₁ : Integrable R₁ := hi.const_mul D
  have hi₂ : Integrable R₂ := (Free.Gauss.OscTime.μ_integrable ha).const_mul _
  have hi₃ : Integrable R₃ := multiplier_energy_integrable ha c b
  have hi₄ : Integrable R₄ :=
    (real_form_time_integrable ha c correctionPolynomial (z • unitPacket ha c) b).const_mul 2
  have hp (t : ℝ) : weightedMultiplier ha c X z b t ≤ (R₁+R₂+R₃+R₄) t := by
    have h := mul_le_mul_of_nonneg_left (multiplier_moving_form ha c t (hX t) z b hb)
      (Free.Gauss.OscTime.μ_pos ha t).le
    simp only [Pi.add_apply,R₁,R₂,R₃,R₄,D,weightedMultiplier,multiplier_energy_form]
    convert h using 1 <;> ring
  have hr : Measurable (fun t => (X t)^(2/3:ℝ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (weightedMultiplier ha c X z b) := by
    have h := (((Free.Gauss.OscTime.μ_cont ha).measurable.aestronglyMeasurable.mul_const kappa).mul
      hr.aestronglyMeasurable).mul (Complex.continuous_re.comp_aestronglyMeasurable
        (evolved_form_measurable ha c Polynomial.X
        (z • unitPacket ha c+b) (z • unitPacket ha c+b)))
    convert h using 1
    ext t
    simp only [weightedMultiplier,Pi.mul_apply]
    ring
  have hiR := ((hi₁.add hi₂).add hi₃).add hi₄
  have hiL := hiR.mono_nonneg hmeas
    (Filter.Eventually.of_forall (weighted_multiplier_nonneg ha c X hX z b))
    (Filter.Eventually.of_forall hp)
  refine ⟨hiL,?_⟩
  have h := integral_mono hiL hiR hp
  have he : (∫ t, (R₁+R₂+R₃+R₄) t) =
      D*(∫ t,Free.Gauss.OscTime.μ a t*X t)+B*‖z‖^2+
      (∫ t,multiplierEnergy ha c b t) := by
    change (∫ t, R₁ t+R₂ t+R₃ t+R₄ t) = _
    have he₁ := integral_add hi₁ hi₂
    have he₂ := integral_add (hi₁.add hi₂) hi₃
    have he₃ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
    simp only [Pi.add_apply] at he₁ he₂ he₃
    rw [he₃,he₂,he₁]
    simp only [R₁,R₂,R₃,R₄,integral_const_mul,Free.Gauss.OscTime.μ_mass ha,
      correction_real_cancellation ha c z b hb,mul_one,mul_zero,add_zero]
  rw [he] at h
  dsimp only [D] at h
  linarith only [h,hC]

theorem multiplier_weighted_required {X : ℝ → ℝ} (hm : Measurable X)
    (hX : ∀ t,0 ≤ X t) (hi : Integrable (fun t => Free.Gauss.OscTime.μ a t*X t))
    (z : ℂ) (b : LineH) (hb : ⟪unitPacket ha c,b⟫_ℂ=0) :
    (∫ t : ℝ, weightedMultiplier ha c X z b t) ≤
      (A*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+B)*‖z‖^2+
      (E*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+271/1000)*‖b‖^2 :=
  (weighted_multiplier_bound ha c hm hX hi z b hb (multiplier_time_required ha c b hb)).2

theorem multiplier_weighted_high_required {X : ℝ → ℝ} (hm : Measurable X)
    (hX : ∀ t,0 ≤ X t) (hi : Integrable (fun t => Free.Gauss.OscTime.μ a t*X t))
    (z : ℂ) (b : LineH) (hb : ∀ n, n<3 → (shifted ha c).repr b n=0) :
    (∫ t : ℝ, weightedMultiplier ha c X z b t) ≤
      (A*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+B)*‖z‖^2+
      (E*(∫ t : ℝ, Free.Gauss.OscTime.μ a t*X t)+201/1000)*‖b‖^2 := by
  have hb₀ : ⟪unitPacket ha c,b⟫_ℂ=0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hb 0 (by decide)
  exact (weighted_multiplier_bound ha c hm hX hi z b hb₀
    (multiplier_time_high_required ha c b hb)).2

end Strichartz.Schmidt.Replace
