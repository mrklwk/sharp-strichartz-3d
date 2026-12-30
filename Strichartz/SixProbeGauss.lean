module

public import Strichartz.SixProbeBase
import all Strichartz.SixProbeBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact square norms and packet realizations for arbitrary centered tilts. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.SixProbe
open Gauss

theorem gauss_linear {b : ℝ} (hb : 0 < b) (w : Plane₂) :
    (∫ t : Plane₂, Real.exp (-b*‖t‖^2 + 2*⟪w,t⟫_ℝ)) = Real.exp (‖w‖^2/b) * (π/b) := by
  rw [← gauss_int hb (b⁻¹ • w),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← Real.exp_add,norm_sub_sq_real,real_inner_smul_right,real_inner_comm w t,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ b⁻¹)]
  congr 1
  field_simp
  ring

variable {p : PlaneH} {r : ℝ} {y : Plane₂} {L : Plane₂ →L[ℝ] ℂ} {A B : ℂ}

theorem tilt_integral (h : centered p r y) (hA : 0 < r-2*A.re)
    (w : Plane₂) (hw : ∀ t, (B * L t).re = ⟪w,t⟫_ℝ) :
    (∫ x, ‖tilt p y L A B x‖^2) = r/(r-2*A.re) * Real.exp (‖w‖^2/(r-2*A.re)) := by
  let b := r-2*A.re
  calc
    _ = ∫ x, r/π * Real.exp (-b*‖x-y‖^2 + 2*⟪w,x-y⟫_ℝ) := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [tilt,norm_mul,mul_pow,hx,Complex.norm_exp,sq (Real.exp _),mul_assoc,← Real.exp_add,
        ← Real.exp_add,← Complex.ofReal_pow]
      congr 2
      simp only [Complex.add_re,hw,Complex.mul_re A,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,b]
      ring
    _ = _ := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun t => Real.exp (-b*‖t‖^2 + 2*⟪w,t⟫_ℝ)) y,
        gauss_linear hA]
      field_simp

theorem mem_tilt (h : centered p r y) (hr : 0 < r) (hA : 0 < r-2*A.re)
    (B : ℂ) (L : Plane₂ →L[ℝ] ℂ) : MemLp (tilt p y L A B) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_tilt _ _ _ _ _)]
  let w := (InnerProductSpace.toDual ℝ Plane₂).symm (Complex.reCLM.comp (B • L))
  have hw (t) : ⟪w,t⟫_ℝ = (B * L t).re := InnerProductSpace.toDual_symm_apply
  by_contra hn
  have hh := (tilt_integral h hA w (fun t => (hw t).symm)).symm.trans (integral_undef hn)
  exact (ne_of_gt (by positivity)) hh

theorem as_packet {a : ℂ} (hp : Width a p) (h : centered p a.re y) (hA : 0 < a.re-2*A.re)
    (B : ℂ) (L : Plane₂ →L[ℝ] ℂ) (C : ℂ) :
    ∃ (a' : ℂ) (q : PlaneH) (b : ℂ), Width a' q ∧ C • probe p y L A B = b • q := by
  let v := probe p y L A B
  by_cases hv : v = 0
  · exact ⟨a,p,0,hp,by change C • v = _; simp [hv]⟩
  let t := (↑‖v‖:ℂ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  refine ⟨a-2*A,t⁻¹ • v,C*t,⟨?_,?_,?_⟩,?_⟩
  · rw [norm_smul,norm_inv,show ‖t‖ = ‖v‖ by simp [t],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · simpa [Complex.mul_re] using hA
  · have he := probe_ae (mem_tilt h hp.2.1 hA B L)
    obtain ⟨_,_,D,M,hD,hm⟩ := hp
    let R := Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ Plane₂ y)
    refine ⟨t⁻¹ * D * Complex.exp (A*(↑‖y‖:ℂ)^2 - B*L y),
      M + B • L - (2*A) • R,
      mul_ne_zero (mul_ne_zero (inv_ne_zero ht) hD) (Complex.exp_ne_zero _),?_⟩
    filter_upwards [Lp.coeFn_smul t⁻¹ v,he,hm] with x hx hu hm'
    rw [hx,Pi.smul_apply,smul_eq_mul]
    unfold v
    rw [hu,tilt,hm',map_sub,← Complex.ofReal_pow ‖x-y‖,norm_sub_sq_real,real_inner_comm y x]
    simp only [_root_.sub_apply,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul,show R x = (↑⟪y,x⟫_ℝ:ℂ) from rfl,
      mul_assoc,← Complex.exp_add]
    congr 3
    push_cast
    ring
  · rw [mul_smul,smul_inv_smul₀ ht]

end Strichartz.Free.Stability.SixProbe
