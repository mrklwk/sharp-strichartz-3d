module

public import Strichartz.RadialAssembly30Tangent
import all Strichartz.RadialAssembly30Tangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact fourth, sixth, and fractional tenth moment tangents at
arbitrary nonnegative Gaussian amplitudes. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem quartic_tangent_amplitude (u : PlaneH) {p : PlaneH} {r β : ℝ} {y : Plane₂}
    (hc : centered p r y) (hr : 0<r) (hβ : 0≤β)
    (hu : Integrable (fun x : Plane₂ => ‖u x‖^4)) :
    (2*r/π)*(4*β^3*(⟪u,disk p r y (1/2:ℂ)⟫_ℂ).re-3*β^4)≤
      4*∫x : Plane₂,‖u x‖^4 := by
  let q := disk p r y (1/2:ℂ)
  have hi : Integrable (fun x : Plane₂ => (conj (u x)*q x).re) := by
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using (L2.integrable_inner (𝕜:=ℂ) u q).re
  have he : ∫x : Plane₂,(conj (u x)*q x).re=(⟪u,q⟫_ℂ).re := by
    rw [L2.inner_def]
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using integral_re (L2.integrable_inner (𝕜:=ℂ) u q)
  have hp := gaussian_fourth_integrable hc hr
  have hh : (∫x : Plane₂,4*β^3*(r/(2*π))*(conj (u x)*q x).re-
      (3*β^4)*‖p x‖^4)≤∫x : Plane₂,‖u x‖^4 := by
    apply integral_mono_ae ((hi.const_mul _).sub (hp.const_mul _)) hu
    filter_upwards [gaussian_cubic_disk hc hr] with x hx
    have hre := congrArg Complex.re (congrArg (fun w : ℂ => conj (u x)*w) hx)
    have hr' : (r/(2*π))*(conj (u x)*q x).re=‖p x‖^2*(conj (u x)*p x).re := by
      dsimp only [q]
      rw [mul_left_comm,Complex.re_ofReal_mul,mul_left_comm,Complex.re_ofReal_mul] at hre
      exact hre
    have hs := RadialLine.complex_power_tangent_amplitude (by norm_num : (2:ℝ)<4) hβ (u x) (p x)
    norm_num only [Real.rpow_natCast] at hs
    change 4*β^3*(r/(2*π))*(conj (u x)*q x).re-(3*β^4)*‖p x‖^4≤‖u x‖^4
    rw [mul_assoc (4*β^3),hr',←mul_assoc]
    simpa only [Real.rpow_natCast,Real.rpow_ofNat] using hs
  rw [integral_sub (hi.const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he,gaussian_fourth_integral hc hr] at hh
  dsimp only [q] at hh
  convert (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)) using 1 <;> ring

open Gauss Gauss.OscTime

theorem free_quartic_tangent_amplitude (u : PlaneH) {p : PlaneH} {a C : ℂ} {β : ℝ}
    (ha : 0<a.re) (hp : ‖p‖=1) (hβ : 0≤β)
    (he : ∀ᵐ x ∂volume,p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ)
    (hi : Integrable (fun x : Plane₂ => ‖planeFlow t u x‖^4)) :
    μ a t*(4*β^3*(⟪u,disk p a.re 0 ((1/2:ℂ)*conj (ρ a t))⟫_ℂ).re-3*β^4)≤
      4*∫x : Plane₂,‖planeFlow t u x‖^4 := by
  have ht := pure_gaussian_centered (Gauss.Line.Fock.Basis.width_pos ha t)
    (by simpa only [planeFlow_norm] using hp) (gaussian_flow_ae ha he t)
  have hh := quartic_tangent_amplitude (planeFlow t u) ht (Gauss.Line.Fock.Basis.width_pos ha t) hβ hi
  rw [mu_width ha,backward_half_overlap u ha hp he] at hh
  exact hh

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Lens
variable {a : ℂ} (ha : 0<a.re)

theorem sixth_tangent_amplitude (u : LineH) {β : ℝ} (hβ : 0≤β)
    (hu : Integrable (fun x : ℝ => ‖u x‖^6)) :
    (2*a.re/π)*(6*β^5*(⟪u,disk ha (powerRadius_range (by norm_num : (2:ℝ)<6))⟫_ℂ).re-5*β^6)≤
      (2*√3)*∫x : ℝ,‖u x‖^6 := by
  have hu' : Integrable (fun x : ℝ => ‖u x‖^(6:ℝ)) := by simpa using hu
  have ht := mul_le_mul_of_nonneg_left (power_tangent_amplitude u ha (by norm_num : (2:ℝ)<6) hβ hu')
    (show 0≤2*√(3:ℝ) by positivity)
  rw [←mul_assoc,groundMoment_sixth ha] at ht
  norm_num at ht ⊢
  exact ht

theorem tenth_tangent_amplitude (u : LineH) {β : ℝ} (hβ : 0≤β)
    (hu : Integrable (fun x : ℝ => ‖u x‖^(10/3:ℝ))) :
    (2*a.re/π)*(10*β^9*(⟪u,disk ha (powerRadius_range (by norm_num : (2:ℝ)<10/3))⟫_ℂ).re-9*β^10)≤
      (∫x : ℝ,‖u x‖^(10/3:ℝ))^3/constant := by
  have ht := div_le_div_of_nonneg_right
    (power_cube_tangent_amplitude u ha (by norm_num : (2:ℝ)<10/3) hβ hu) constant_pos.le
  rw [groundMoment_tenth ha] at ht
  norm_num only [show (3:ℝ)*(10/3)=10 by norm_num,show (3:ℝ)*(10/3)-1=9 by norm_num] at ht
  have hh (x : ℝ) : (constant*(2*a.re/π)*x)/constant=(2*a.re/π)*x := by
    field_simp [constant_pos.ne']
  rw [hh] at ht
  norm_num at ht
  exact ht

open Gauss.Line.Fock.Basis Gauss.OscTime RadialWitness

theorem free_sixth_tangent_amplitude (v : LineH) (t : ℝ) {β : ℝ} (hβ : 0≤β)
    (hu : Integrable (fun x : ℝ => ‖lineFlow t v x‖^6)) :
    μ a t*(6*β^5*(⟪v,diskAt ha ((2/3:ℂ)*conj (ρ a t))⟫_ℂ).re-5*β^6)≤
      (2*√3)*∫x : ℝ,‖lineFlow t v x‖^6 := by
  have hh : (fun x : ℝ => ‖rephased ha t v x‖^6)=ᵐ[volume]
      fun x => ‖lineFlow t v x‖^6 := by
    filter_upwards [rephased_norm_ae ha t v] with x hx
    rw [hx]
  have ht := sixth_tangent_amplitude (Gauss.Line.Fock.Basis.width_pos ha t)
    (rephased ha t v) hβ (hu.congr hh.symm)
  rw [←diskAt_eq _ (powerRadius_range (by norm_num : (2:ℝ)<6)),
    backward_disk_overlap ha _ (powerRadius_range (by norm_num : (2:ℝ)<6)),
    integral_congr_ae hh,mu_width ha] at ht
  norm_num only [powerRadius,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] at ht
  exact ht

theorem free_tenth_tangent_amplitude (v : LineH) (t : ℝ) {β : ℝ} (hβ : 0≤β)
    (hu : Integrable (fun x : ℝ => ‖lineFlow t v x‖^(10/3:ℝ))) :
    μ a t*(10*β^9*(⟪v,diskAt ha ((2/5:ℂ)*conj (ρ a t))⟫_ℂ).re-9*β^10)≤
      (∫x : ℝ,‖lineFlow t v x‖^(10/3:ℝ))^3/Lens.constant := by
  have hh : (fun x : ℝ => ‖rephased ha t v x‖^(10/3:ℝ))=ᵐ[volume]
      fun x => ‖lineFlow t v x‖^(10/3:ℝ) := by
    filter_upwards [rephased_norm_ae ha t v] with x hx
    rw [hx]
  have ht := tenth_tangent_amplitude (Gauss.Line.Fock.Basis.width_pos ha t)
    (rephased ha t v) hβ (hu.congr hh.symm)
  rw [←diskAt_eq _ (powerRadius_range (by norm_num : (2:ℝ)<10/3)),
    backward_disk_overlap ha _ (powerRadius_range (by norm_num : (2:ℝ)<10/3)),
    integral_congr_ae hh,mu_width ha] at ht
  norm_num only [powerRadius,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] at ht
  exact ht

end Strichartz.Free.Stability.SixProbe.RadialLine
