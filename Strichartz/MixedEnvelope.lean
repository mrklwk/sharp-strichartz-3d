module

public import Strichartz.MixedTimeDerivative
import all Strichartz.MixedTimeDerivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The domination hypotheses for differentiation follow from the two
ordinary mixed moments. No finite expansion or extra regularity is needed. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.MixedDerivative
set_option maxHeartbeats 1200000
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
variable {μ : Measure T} {ν : Measure X} [SFinite ν]

theorem envelope_from_powers {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => ‖f x‖^(10/3:ℝ)) ν)
    (hj : Integrable (fun x => ‖g x‖^(10/3:ℝ)) ν) :
    Integrable (envelope f g) ν ∧
    (∫ x, envelope f g x ∂ν) ≤ 2^(10/3:ℝ)*
      ((∫ x, ‖f x‖^(10/3:ℝ) ∂ν)+(∫ x, ‖g x‖^(10/3:ℝ) ∂ν)) := by
  have hb (x:X) : envelope f g x ≤ 2^(10/3:ℝ)*(‖f x‖^(10/3:ℝ)+‖g x‖^(10/3:ℝ)) :=
    add_rpow_bound (norm_nonneg _) (norm_nonneg _) (by norm_num)
  have h := (hi.add hj).const_mul (2^(10/3:ℝ))
  refine ⟨h.mono' (envelope_measurable hf hg).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (by unfold envelope; positivity)]; exact hb x),?_⟩
  have hh := integral_mono_of_nonneg (.of_forall fun x => by unfold envelope; positivity) h (.of_forall hb)
  simpa only [Pi.add_apply,integral_const_mul,integral_add hi hj] using hh

theorem mixed_envelope_integrable {f g : T × X → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : ∀ᵐ t ∂μ, Integrable (fun x => ‖f (t,x)‖^(10/3:ℝ)) ν)
    (hj : ∀ᵐ t ∂μ, Integrable (fun x => ‖g (t,x)‖^(10/3:ℝ)) ν)
    (hF : Integrable (fun t => (∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ)
    (hG : Integrable (fun t => (∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)) μ) :
    (∀ᵐ t ∂μ, Integrable (envelope (fun x => f (t,x)) (fun x => g (t,x))) ν) ∧
    Integrable (fun t => (sectionEnvelope (ν:=ν) f g t)^(3/2:ℝ)) μ := by
  have he : ∀ᵐ t ∂μ, Integrable (envelope (fun x => f (t,x)) (fun x => g (t,x))) ν ∧
      (sectionEnvelope (ν:=ν) f g t) ≤ 2^(10/3:ℝ)*
        ((∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν)+(∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν)) := by
    filter_upwards [hi,hj] with t ht hu
    exact envelope_from_powers (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) ht hu
  refine ⟨he.mono fun t ht => ht.1,?_⟩
  refine ((hF.add hG).const_mul ((2^(10/3:ℝ))^(3/2:ℝ)*2^(3/2:ℝ))).mono'
    ((sectionEnvelope_measurable hf hg).pow_const (3/2:ℝ)).aestronglyMeasurable ?_
  filter_upwards [he] with t ht
  have hA : 0 ≤ ∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν := integral_nonneg fun _ => by positivity
  have hB : 0 ≤ ∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν := integral_nonneg fun _ => by positivity
  have hE : 0 ≤ sectionEnvelope (ν:=ν) f g t := integral_nonneg fun _ => by unfold envelope; positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hE _)]
  calc
    (sectionEnvelope (ν:=ν) f g t)^(3/2:ℝ) ≤
        (2^(10/3:ℝ)*((∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν)+(∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν)))^(3/2:ℝ) :=
      Real.rpow_le_rpow hE ht.2 (by norm_num)
    _ = (2^(10/3:ℝ))^(3/2:ℝ)*
        ((∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν)+(∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν))^(3/2:ℝ) :=
      Real.mul_rpow (by positivity) (add_nonneg hA hB)
    _ ≤ (2^(10/3:ℝ))^(3/2:ℝ)*(2^(3/2:ℝ)*
        ((∫ x, ‖f (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ)+(∫ x, ‖g (t,x)‖^(10/3:ℝ) ∂ν)^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_rpow_bound hA hB (by norm_num)) (by positivity)
    _ = _ := by dsimp only [Pi.add_apply]; ring

end Strichartz.MixedDerivative
