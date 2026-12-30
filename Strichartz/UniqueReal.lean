module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import all Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Fourier uniqueness with a real density
A difference of two finite measures on the invariant space is determined
by its characteristic function. We use the positive densities |g|+g and |g|.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} {J : X → E} {g : X → ℝ} {F : E → ℂ}

def collisionChar (b z : E) : ℂ := Complex.exp ((⟪z,b⟫_ℝ : ℂ) * Complex.I)

theorem collisionChar_measurable (b : E) : Measurable (collisionChar b) := by
  unfold collisionChar
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem collisionChar_norm (b z : E) : ‖collisionChar b z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def weighted_image (μ : Measure X) (J : X → E) (g : X → ℝ) :=
  (μ.withDensity (fun x => ENNReal.ofReal (g x))).map J

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem weighted_finite (J : X → E) (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) :
    IsFiniteMeasure (weighted_image μ J g) := by
  letI : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (g x))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      hg.aestronglyMeasurable (ae_of_all _ hn)).mpr hg)
  unfold weighted_image
  infer_instance

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem weighted_eval (hJ : Measurable J) (hg : Integrable g μ)
    (hn : ∀ x, 0 ≤ g x) (hF : Measurable F) :
    (∫ y, F y ∂weighted_image μ J g) = ∫ x, (g x : ℂ) * F (J x) ∂μ := by
  unfold weighted_image
  rw [integral_map hJ.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [ENNReal.toReal_ofReal (hn x)];exact Complex.real_smul

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem density_add (hg : Integrable g μ) (hJ : Measurable J) (hF : Measurable F)
    (hi : Integrable (fun x => (g x : ℂ) * F (J x)) μ) :
    (∫ x, ((|g x| + g x : ℝ) : ℂ) * F (J x) ∂μ) =
      (∫ x, ((|g x| : ℝ) : ℂ) * F (J x) ∂μ) + ∫ x, (g x : ℂ) * F (J x) ∂μ := by
  have ha : Integrable (fun x => ((|g x| : ℝ) : ℂ) * F (J x)) μ := by
    refine hi.mono ((hg.abs.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
      (hF.comp hJ).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simp
  simp_rw [Complex.ofReal_add,add_mul]
  exact integral_add ha hi

variable [SecondCountableTopology E] [CompleteSpace E]

theorem real_density_unique (hJ : Measurable J) (hg : Integrable g μ)
    (h : ∀ b : E, (∫ x, (g x : ℂ) * collisionChar b (J x) ∂μ) = 0)
    (hF : Measurable F) (hi : Integrable (fun x => (g x : ℂ) * F (J x)) μ) :
    (∫ x, (g x : ℂ) * F (J x) ∂μ) = 0 := by
  have hn : ∀ x, 0 ≤ |g x| + g x := fun x => neg_le_iff_add_nonneg.mp (neg_le_abs (g x))
  have ha : ∀ x, 0 ≤ |g x| := fun x => abs_nonneg _
  have hg' : Integrable (fun x => |g x| + g x) μ := hg.abs.add hg
  letI := weighted_finite J hg' hn
  letI := weighted_finite J hg.abs ha
  have eq : weighted_image μ J (fun x => |g x| + g x) = weighted_image μ J (fun x => |g x|) := by
    apply Measure.ext_of_charFun
    funext b
    change (∫ y, collisionChar b y ∂weighted_image μ J (fun x => |g x| + g x)) =
      (∫ y, collisionChar b y ∂weighted_image μ J (fun x => |g x|))
    have hχ := collisionChar_measurable b
    have hb : Integrable (fun x => (g x : ℂ) * collisionChar b (J x)) μ := by
      refine hg.mono ((hg.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        (hχ.comp hJ).aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by simp
    rw [weighted_eval hJ hg' hn hχ, weighted_eval hJ hg.abs ha hχ,
      density_add hg hJ hχ hb,h b,add_zero]
  have hw := congrArg (fun m => ∫ y, F y ∂m) eq
  rw [weighted_eval hJ hg' hn hF,weighted_eval hJ hg.abs ha hF,density_add hg hJ hF hi] at hw
  exact add_left_cancel (hw.trans (add_zero _).symm)

end Strichartz.Free
