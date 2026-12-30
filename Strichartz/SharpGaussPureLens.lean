module

public import Strichartz.SharpGaussPacket
import all Strichartz.SharpGaussPacket

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Pulling an integrable signed observable into centered lens coordinates -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Gauss
open Lens

def back (a b θ : ℝ) := (time θ - b)/a^2

theorem back_eq {a : ℝ} (ha : 0 < a) (b θ : ℝ) : a^2*back a b θ+b = time θ := by
  unfold back
  field_simp
  ring

private theorem back_good {a : ℝ} (ha : 0 < a) (b : ℝ) {P : ℝ → Prop} (h : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ θ ∂volume.restrict window, P (back a b θ) := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' measured]
  let q := fun t : ℝ => arctan (2*(a^2*t+b))
  have hd : DifferentiableOn ℝ q {t | ¬ P t} := by
    exact (show DifferentiableOn ℝ (fun t : ℝ => 2*(a^2*t+b)) {t | ¬ P t} by fun_prop).arctan
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd h)
  intro θ hθ
  refine ⟨back a b θ,hθ.1,?_⟩
  rw [show q _ = arctan (2*(a^2*back a b θ+b)) from rfl,back_eq ha,time,
    show 2*(tan θ/2) = tan θ by ring,arctan_tan hθ.2.1 hθ.2.2]

private theorem local_finite {u v : Lens.Space → ℝ} {r : ℝ} (hr : 0 < r) (q : Lens.Space)
    (hu : Integrable u) (h : ∀ᵐ x ∂volume, u x = r^5*v (r • x+q)) : Integrable v := by
  letI := Lens.haar
  have hi := (measurePreserving_sub_right volume q).integrable_comp_of_integrable
    (dilate_finite (inv_pos.mpr hr).ne' hu)
  apply (hi.const_mul ((r^5)⁻¹)).congr
  have hh := (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hr).ne').ae h
  filter_upwards [(measurePreserving_sub_right volume q).quasiMeasurePreserving.ae hh] with y hy
  change (r^5)⁻¹ * u (r⁻¹ • (y-q)) = v y
  rw [hy,smul_inv_smul₀ hr.ne',sub_add_cancel,inv_mul_cancel_left₀ (by positivity)]

private theorem local_slice {u v : Lens.Space → ℝ} {a θ : ℝ} (ha : 0 < a) (hθ : θ ∈ window)
    (q : Lens.Space)
    (h : ∀ᵐ x ∂volume, u x = (a*cos θ)^5*v ((a*cos θ) • x+q)) :
    |rate θ/a^2| • (∫ x, u x) = 1/2 * (∫ x, v x) := by
  letI := Lens.haar
  have hc := cos_pos_of_mem_Ioo hθ
  rw [integral_congr_ae h,integral_const_mul,dilate (fun x => v (x+q))
    (by positivity : a*cos θ ≠ 0),abs_of_pos (by positivity : 0 < ((a*cos θ)^3)⁻¹),integral_add_right_eq_self,
    abs_of_pos (by unfold rate; positivity : 0 < rate θ/a^2),smul_eq_mul,rate]
  field_simp

theorem lens_integral {a : ℝ} (ha : 0 < a) (b : ℝ) {P G : ℝ × Lens.Space → ℝ}
    (hi : Integrable P) (hm : Measurable G) (q : ℝ → Lens.Space)
    (h : ∀ θ ∈ window, ∀ᵐ x ∂volume, P (back a b θ,x) =
      (a*cos θ)^5*G (θ,(a*cos θ) • x + q θ)) :
    Integrable G ((volume.restrict window).prod volume) ∧
      (∫ z, P z) = 1/2 * ∫ z, G z ∂(volume.restrict window).prod volume := by
  have hd (θ : ℝ) (hθ : θ ∈ window) :
      HasDerivWithinAt (back a b) (rate θ/a^2) window θ :=
    ((deriv_time θ hθ).sub_const b).div_const (a^2)
  have hj : InjOn (back a b) window := by
    intro u hu v hv he
    apply inj_time hu hv
    rw [← back_eq ha b u,← back_eq ha b v,he]
  have he : back a b '' window = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨θ,hθ,ht⟩ : a^2*t+b ∈ time '' window := by rw [image_time]; trivial
    refine ⟨θ,hθ,?_⟩
    rw [back,ht,add_sub_cancel_right,mul_div_cancel_left₀ _ (by positivity)]
  rw [Measure.volume_eq_prod] at hi
  have hf : Integrable G ((volume.restrict window).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [back_good ha b hi.prod_right_ae,ae_restrict_mem measured] with θ ht hθ
      exact local_finite (mul_pos ha (cos_pos_of_mem_Ioo hθ)) (q θ) ht (h θ hθ)
    · have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measured hd hj
        (fun t => ∫ x, ‖P (t,x)‖)
      rw [he,integrableOn_univ] at hh
      apply ((hh.mp hi.norm.integral_prod_left).const_mul (2:ℝ)).congr
      filter_upwards [ae_restrict_mem measured] with θ hθ
      have hx : ∀ᵐ x ∂volume, ‖P (back a b θ,x)‖ =
          (a*cos θ)^5*‖G (θ,(a*cos θ) • x + q θ)‖ := by
        filter_upwards [h θ hθ] with x hx
        have hc := cos_pos_of_mem_Ioo hθ
        rw [hx,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (a*cos θ)^5)]
      have hs := local_slice (u := fun x => ‖P (back a b θ,x)‖)
        (v := fun x => ‖G (θ,x)‖) ha hθ (q θ) hx
      change 2 * (|rate θ/a^2| • (∫ x, ‖P (back a b θ,x)‖)) = _
      rw [hs]
      ring
  refine ⟨hf,?_⟩
  have hk := integral_image_eq_integral_abs_deriv_smul measured hd hj (fun t => ∫ x, P (t,x))
  rw [he,setIntegral_univ] at hk
  change (∫ z, P z ∂volume.prod volume) = _
  rw [integral_prod _ hi,integral_prod _ hf,hk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measured] with θ hθ
  exact local_slice (u := fun x => P (back a b θ,x)) (v := fun x => G (θ,x))
    ha hθ (q θ) (h θ hθ)

end Strichartz.Free.Gauss
