module

public import Strichartz.LensInverse
import all Strichartz.LensInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Finiteness after compactification
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Lens

theorem ae_theta {P : ℝ → Prop} (h : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ θ ∂volume.restrict window, P (time θ) := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured]
  have hd : DifferentiableOn ℝ (fun x : ℝ => arctan (2*x)) {t | ¬ P t} :=
    (differentiable_arctan.comp (show Differentiable ℝ (fun x : ℝ => 2*x) by fun_prop)).differentiableOn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  rintro θ ⟨he,hθ⟩
  exact ⟨time θ,he,by dsimp only; rw [show 2*time θ = tan θ by unfold time; ring,arctan_tan hθ.1 hθ.2]⟩

theorem ae_shift {P : ℝ → Prop} (h : ∀ᵐ θ ∂volume.restrict window, P (θ+π)) :
    ∀ᵐ θ ∂volume.restrict (Ioo (π/2) (π/2 + π)), P θ := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured] at h
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hd : DifferentiableOn ℝ (fun x : ℝ => x+π) ({θ : ℝ | ¬ P (θ+π)} ∩ window) :=
    (differentiable_id.add_const π).differentiableOn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  rintro θ ⟨he,ha,hb⟩
  exact ⟨θ-π,⟨by simpa using he,by unfold window; constructor <;> linarith⟩,by ring⟩

theorem ae_period {P : ℝ → Prop} (h : ∀ᵐ θ ∂volume.restrict window, P θ)
    (h' : ∀ᵐ θ ∂volume.restrict window, P (θ+π)) :
    ∀ᵐ θ ∂volume.restrict period, P θ := by
  have h₂ := ae_shift h'
  unfold window at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h h₂
  unfold period
  rw [← Ioc_union_Ioc_eq_Ioc (show -(π/2) ≤ π/2 by linarith [pi_pos])
    (show π/2 ≤ π/2+π by linarith [pi_pos]),ae_restrict_union_iff]
  exact ⟨h,h₂⟩


theorem full_finite {v : ℝ × Space → ℂ} (h : Reflection v)
    (hf : IntegrableOn (slice v) window) : IntegrableOn (slice v) period := by
  have hd (θ : ℝ) (_ : θ ∈ window) :
      HasDerivWithinAt (fun x => x+π) (1:ℝ) window θ :=
    ((hasDerivAt_id' θ).add_const π).hasDerivWithinAt
  have hi : InjOn (fun x : ℝ => x+π) window := fun _ _ _ _ e => add_right_cancel e
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measured hd hi (slice v)
  have hset : (fun x => x+π) '' window = Ioo (π/2) (π/2+π) := by
    ext θ
    constructor
    · rintro ⟨x,⟨ha,hb⟩,rfl⟩
      constructor <;> linarith
    · rintro ⟨ha,hb⟩
      exact ⟨θ-π,by unfold window; constructor <;> linarith,by ring⟩
  simp only [hset,abs_one,one_smul] at he
  have hg := he.mpr (hf.congr_fun_ae (h.slices.mono fun _ hh => hh.symm))
  unfold period
  rw [← Ioc_union_Ioc_eq_Ioc (show -(π/2) ≤ π/2 by linarith [pi_pos])
    (show π/2 ≤ π/2+π by linarith [pi_pos]),integrableOn_union]
  exact ⟨(integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hf,
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hg⟩

theorem inverse_finite {u : ℝ × Space → ℂ} (hu : Measurable u)
    (hi : Integrable (fun z => density (u z))) :
    Integrable (fun z => density (inverse u z)) normalized := by
  rw [Measure.volume_eq_prod] at hi
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measured deriv_time inj_time (slice u)
  rw [image_time,integrableOn_univ] at he
  have hslice : IntegrableOn (slice (inverse u)) window := by
    have he' := he.mp hi.integral_prod_left
    apply (he'.const_mul 2).congr
    filter_upwards [(identity_inverse u).slice_eq] with θ hθ
    rw [hθ]
    ring
  rw [normalized_finite]
  have hm : Measurable (fun z => density (inverse u z)) :=
    (inverse_measurable hu).norm.pow_const _
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_period ?_ ?_,?_⟩
  · filter_upwards [ae_restrict_mem measured,ae_theta hi.prod_right_ae] with θ ht hs
    have hc := cos_pos_of_mem_Ioo ht
    apply ((dilate_finite (inv_ne_zero hc.ne') hs).const_mul ((((cos θ)^(3/2:ℝ))⁻¹) ^ (10/3:ℝ))).congr
    filter_upwards with x
    simp only [inverse,if_pos ht,density,first_norm u ht,
      Real.mul_rpow (by positivity : 0 ≤ ((cos θ)^(3/2:ℝ))⁻¹) (norm_nonneg _)]
  · filter_upwards [ae_restrict_mem measured,ae_theta hi.prod_right_ae] with θ ht hs
    have hc := cos_pos_of_mem_Ioo ht
    have hh : θ+π ∉ window := by intro h; linarith only [ht.1,h.2]
    apply ((dilate_finite (neg_ne_zero.mpr (inv_ne_zero hc.ne')) hs).const_mul
      ((((cos θ)^(3/2:ℝ))⁻¹) ^ (10/3:ℝ))).congr
    filter_upwards with x
    simp only [inverse,if_neg hh,add_sub_cancel_right,density,first_norm u ht,
      Real.mul_rpow (by positivity : 0 ≤ ((cos θ)^(3/2:ℝ))⁻¹) (norm_nonneg _),neg_smul,smul_neg]
  · have hn (z : ℂ) : ‖density z‖ = density z :=
      Real.norm_of_nonneg (by unfold density; positivity)
    simp only [hn]
    exact full_finite (reflect_inverse u) hslice

end Strichartz.Lens
