module

public import Strichartz.UniqueReal
import all Strichartz.UniqueReal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Complex densities and the Fourier uniqueness test -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} {J : X → E} {g : X → ℂ} {F : E → ℂ}

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem collisionChar_neg (b z : E) : collisionChar (-b) z = conj (collisionChar b z) := by
  simp [collisionChar,← Complex.exp_conj]

theorem integrable_collisionChar (hJ : Measurable J) (hg : Integrable g μ) (b : E) :
    Integrable (fun x => g x * collisionChar b (J x)) μ := by
  refine hg.mono (hg.aestronglyMeasurable.mul
    ((collisionChar_measurable b).comp hJ).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by simp

theorem collisionChar_real_imag (hJ : Measurable J) (hg : Integrable g μ)
    (h : ∀ b : E, (∫ x, g x * collisionChar b (J x) ∂μ) = 0) (b : E) :
    (∫ x, ((g x).re : ℂ) * collisionChar b (J x) ∂μ) = 0 ∧
    (∫ x, ((g x).im : ℂ) * collisionChar b (J x) ∂μ) = 0 := by
  have hv : Integrable (fun x => conj (g x)) μ := by
    refine hg.mono (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simp
  have he : (∫ x, conj (g x) * collisionChar b (J x) ∂μ) = 0 := by
    have he' := congrArg (conj : ℂ → ℂ) (h (-b))
    have H := (integral_conj (μ := μ) (f := fun x => g x * collisionChar (-b) (J x))).trans he'
    simpa only [map_mul,collisionChar_neg,starRingEnd_self_apply,map_zero] using H
  have hp := integrable_collisionChar hJ hg b
  have hq := integrable_collisionChar hJ hv b
  constructor
  · simp_rw [Complex.re_eq_add_conj,div_mul_eq_mul_div,add_mul]
    refine (integral_div (μ := μ) (2:ℂ)
      (fun x => g x * collisionChar b (J x) + conj (g x) * collisionChar b (J x))).trans ?_
    erw [integral_add hp hq,h b,he,add_zero,zero_div]
  · simp_rw [Complex.im_eq_sub_conj,div_mul_eq_mul_div,sub_mul]
    refine (integral_div (μ := μ) (2*Complex.I)
      (fun x => g x * collisionChar b (J x) - conj (g x) * collisionChar b (J x))).trans ?_
    erw [integral_sub hp hq,h b,he,sub_zero,zero_div]

variable [SecondCountableTopology E] [CompleteSpace E]

theorem complex_density_unique (hJ : Measurable J) (hg : Integrable g μ)
    (h : ∀ b : E, (∫ x, g x * collisionChar b (J x) ∂μ) = 0)
    (hF : Measurable F) (hi : Integrable (fun x => g x * F (J x)) μ) :
    (∫ x, g x * F (J x) ∂μ) = 0 := by
  have hr : Integrable (fun x => (g x).re) μ := hg.re
  have hm : Integrable (fun x => (g x).im) μ := hg.im
  have ha : Integrable (fun x => ((g x).re : ℂ) * F (J x)) μ := by
    refine hi.mono ((hr.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
      (hF.comp hJ).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
  have hb : Integrable (fun x => ((g x).im : ℂ) * F (J x)) μ := by
    refine hi.mono ((hm.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
      (hF.comp hJ).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _)
  have h₁ := real_density_unique hJ hr (fun b => (collisionChar_real_imag hJ hg h b).1) hF ha
  have h₂ := real_density_unique hJ hm (fun b => (collisionChar_real_imag hJ hg h b).2) hF hb
  have eq : (fun x => g x * F (J x)) = fun x =>
      ((g x).re : ℂ) * F (J x) + ((g x).im : ℂ) * F (J x) * Complex.I := by
    funext x
    rw [mul_right_comm ((g x).im : ℂ), ← add_mul, Complex.re_add_im]
  have he : (∫ x, ((g x).im : ℂ) * F (J x) * Complex.I ∂μ) = 0 :=
    (integral_mul_const (μ := μ) Complex.I (fun x => ((g x).im : ℂ) * F (J x))).trans
      (by erw [h₂,zero_mul])
  rw [eq,integral_add ha (hb.mul_const _),he,h₁,add_zero]

end Strichartz.Free
