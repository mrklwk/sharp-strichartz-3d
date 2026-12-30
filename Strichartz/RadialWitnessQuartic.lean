module

public import Strichartz.RadialWitnessRotation
import all Strichartz.RadialWitnessRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The fourth-power tangent at a physical centered Gaussian is exactly
its radial disk pairing at radius one half. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem complex_quartic_tangent (u p : ℂ) :
    4*‖p‖^2*(conj u*p).re-3*‖p‖^4≤‖u‖^4 := by
  have hi : (conj u*p).re≤‖u‖*‖p‖ := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm (conj u*p)
  have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0≤4*‖p‖^2)
  have hp : 0≤(‖u‖-‖p‖)^2*(‖u‖^2+2*‖u‖*‖p‖+3*‖p‖^2) := by positivity
  nlinarith only [hm,hp]

theorem gaussian_fourth_integral {p : PlaneH} {r : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) :
    (∫x : Plane₂,‖p x‖^4)=r/(2*π) := by
  have he : (fun x : Plane₂ => ‖p x‖^4)=ᵐ[volume]
      fun x => (r/π)^2*exp (-(2*r)*‖x-y‖^2) := by
    filter_upwards [hc] with x hx
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,hx,mul_pow,←exp_natCast_mul]
    congr 2
    norm_num
    ring
  rw [integral_congr_ae he,integral_const_mul,gauss_int (by positivity : 0<2*r)]
  field_simp

theorem gaussian_fourth_integrable {p : PlaneH} {r : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) : Integrable (fun x : Plane₂ => ‖p x‖^4) :=
  Integrable.of_integral_ne_zero ((gaussian_fourth_integral hc hr).trans_ne
    (div_pos hr (by positivity)).ne')

/-- The cubic physical Gaussian is exactly the disk test at radius one half. -/
theorem gaussian_cubic_disk {p : PlaneH} {r : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) :
    ∀ᵐ x : Plane₂ ∂volume,
      (↑(r/(2*π)):ℂ)*disk p r y (1/2:ℂ) x=(↑(‖p x‖^2):ℂ)*p x := by
  have hz : ‖(1/2:ℂ)‖<1 := by norm_num
  filter_upwards [hc,disk_ae hc hr hz] with x hx hd
  rw [hd,hx]
  have he : -((r:ℂ)*(1/2)/(1-(1/2:ℂ)))*(↑‖x-y‖:ℂ)^2=
      ((-r*‖x-y‖^2:ℝ):ℂ) := by push_cast; ring
  rw [he,←Complex.ofReal_exp]
  push_cast
  ring

/-- Exact Gaussian tangent lower bound for an actual spatial fourth moment. -/
theorem quartic_tangent (u : PlaneH) {p : PlaneH} {r : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r)
    (hu : Integrable (fun x : Plane₂ => ‖u x‖^4)) :
    (2*r/π)*(4*(⟪u,disk p r y (1/2:ℂ)⟫_ℂ).re-3)≤4*∫x : Plane₂,‖u x‖^4 := by
  let q := disk p r y (1/2:ℂ)
  have hi : Integrable (fun x : Plane₂ => (conj (u x)*q x).re) := by
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using (L2.integrable_inner (𝕜:=ℂ) u q).re
  have he : ∫x : Plane₂,(conj (u x)*q x).re=(⟪u,q⟫_ℂ).re := by
    rw [L2.inner_def]
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using integral_re (L2.integrable_inner (𝕜:=ℂ) u q)
  have hp := gaussian_fourth_integrable hc hr
  have hh : (∫x : Plane₂,4*(r/(2*π))*(conj (u x)*q x).re-3*‖p x‖^4)≤
      ∫x : Plane₂,‖u x‖^4 := by
    apply integral_mono_ae ((hi.const_mul _).sub (hp.const_mul _)) hu
    filter_upwards [gaussian_cubic_disk hc hr] with x hx
    have hre := congrArg Complex.re (congrArg (fun w : ℂ => conj (u x)*w) hx)
    have hr' : (r/(2*π))*(conj (u x)*q x).re=‖p x‖^2*(conj (u x)*p x).re := by
      dsimp only [q]
      rw [mul_left_comm,Complex.re_ofReal_mul,mul_left_comm,Complex.re_ofReal_mul] at hre
      exact hre
    have hs := complex_quartic_tangent (u x) (p x)
    change 4*(r/(2*π))*(conj (u x)*q x).re-3*‖p x‖^4≤‖u x‖^4
    nlinarith only [hs,hr']
  rw [integral_sub (hi.const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he,gaussian_fourth_integral hc hr] at hh
  dsimp only [q] at hh
  convert (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)) using 1 <;> ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
