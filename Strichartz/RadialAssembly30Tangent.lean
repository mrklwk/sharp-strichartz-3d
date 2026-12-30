module

public import Strichartz.RadialWitnessPurePhase
import all Strichartz.RadialWitnessPurePhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Tangents at arbitrary nonnegative amplitudes of the physical Gaussian.
These are the amplitude parameters used in the radial endpoint table. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock

theorem complex_power_tangent_amplitude {q β : ℝ} (hq : 2<q) (hβ : 0≤β) (u p : ℂ) :
    q*β^(q-1)*‖p‖^(q-2)*(conj u*p).re-(q-1)*β^q*‖p‖^q≤‖u‖^q := by
  have ht := complex_power_tangent hq u ((β:ℂ)*p)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hβ,
    Real.mul_rpow hβ (norm_nonneg p),Real.mul_rpow hβ (norm_nonneg p)] at ht
  have he : (conj u*((β:ℂ)*p)).re=β*(conj u*p).re := by
    rw [mul_left_comm,Complex.re_ofReal_mul]
  rw [he] at ht
  have hb : β^(q-2)*β=β^(q-1) := by
    calc
      _ = β^(q-2)*β^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_add_of_nonneg hβ (by linarith) (by norm_num)]
        congr 1
        ring
  calc
    _ = q*(β^(q-2)*‖p‖^(q-2))*(β*(conj u*p).re)-(q-1)*(β^q*‖p‖^q) := by
      rw [←hb]
      ring
    _ ≤ _ := ht

/-- Exact spatial tangent with a freely chosen Gaussian amplitude. -/
theorem power_tangent_amplitude (u : LineH) {a : ℂ} (ha : 0<a.re) {q β : ℝ}
    (hq : 2<q) (hβ : 0≤β) (hu : Integrable (fun x : ℝ => ‖u x‖^q)) :
    groundMoment ha q*(q*β^(q-1)*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-
      (q-1)*β^q)≤∫x : ℝ,‖u x‖^q := by
  let v := disk ha (powerRadius_range hq)
  let p := unitPacket ha 0
  have hi : Integrable (fun x : ℝ => (conj (u x)*v x).re) := by
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using (L2.integrable_inner (𝕜:=ℂ) u v).re
  have he : (∫x : ℝ,(conj (u x)*v x).re)=(⟪u,v⟫_ℂ).re := by
    rw [L2.inner_def]
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using integral_re (L2.integrable_inner (𝕜:=ℂ) u v)
  have hp := ground_power_integrable ha (by linarith : 0<q)
  have hh : (∫x : ℝ,q*β^(q-1)*groundMoment ha q*(conj (u x)*v x).re-
      ((q-1)*β^q)*‖p x‖^q)≤∫x : ℝ,‖u x‖^q := by
    apply integral_mono_ae ((hi.const_mul _).sub (hp.const_mul _)) hu
    have hv := powerVector_ae ha hq
    rw [powerVector_disk] at hv
    filter_upwards [hv,Lp.coeFn_smul (groundMoment ha q:ℂ) v] with x hx hy
    change ((groundMoment ha q:ℂ) • v) x=_ at hx
    rw [hy,Pi.smul_apply,smul_eq_mul] at hx
    have hre := congrArg Complex.re (congrArg (fun w : ℂ => conj (u x)*w) hx)
    rw [mul_left_comm,Complex.re_ofReal_mul,mul_left_comm,Complex.re_ofReal_mul] at hre
    have ht := complex_power_tangent_amplitude hq hβ (u x) (p x)
    change q*β^(q-1)*groundMoment ha q*(conj (u x)*v x).re-
      ((q-1)*β^q)*‖p x‖^q≤‖u x‖^q
    dsimp only [p] at ht ⊢
    rw [mul_assoc (q*β^(q-1)),hre,←mul_assoc]
    exact ht
  rw [integral_sub (hi.const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he] at hh
  change q*β^(q-1)*groundMoment ha q*(⟪u,v⟫_ℂ).re-
    ((q-1)*β^q)*groundMoment ha q≤_ at hh
  convert hh using 1
  dsimp only [v]
  ring

/-- Cubing the spatial tangent gives the amplitude of degree 3q-1. -/
theorem power_cube_tangent_amplitude (u : LineH) {a : ℂ} (ha : 0<a.re) {q β : ℝ}
    (hq : 2<q) (hβ : 0≤β) (hu : Integrable (fun x : ℝ => ‖u x‖^q)) :
    (groundMoment ha q)^3*(3*q*β^(3*q-1)*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-
      (3*q-1)*β^(3*q))≤(∫x : ℝ,‖u x‖^q)^3 := by
  have h1 := mul_le_mul_of_nonneg_left (power_tangent_amplitude u ha hq hβ hu)
    (show 0≤3*(groundMoment ha q*β^q)^2 by positivity)
  have h2 := cube_tangent (integral_nonneg (μ:=volume) fun x : ℝ => Real.rpow_nonneg (norm_nonneg (u x)) q)
    (mul_nonneg (groundMoment_pos ha (by linarith : 0<q)).le (Real.rpow_nonneg hβ q))
  have he1 : (β^q)^2*β^(q-1)=β^(3*q-1) := by
    rw [←Real.rpow_mul_natCast hβ,
      ←Real.rpow_add_of_nonneg hβ (by norm_num; linarith : 0≤q*(2:ℕ)) (by linarith : 0≤q-1)]
    congr 1
    norm_num
    ring
  have he2 : (β^q)^3=β^(3*q) := by
    rw [←Real.rpow_mul_natCast hβ]
    congr 1
    ring
  have hex : 3*(groundMoment ha q*β^q)^2*
      (groundMoment ha q*(q*β^(q-1)*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-(q-1)*β^q))-
      2*(groundMoment ha q*β^q)^3 =
      (groundMoment ha q)^3*(3*q*β^(3*q-1)*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-
        (3*q-1)*β^(3*q)) := by
    rw [←he1,←he2]
    ring
  linarith only [h1,h2,hex]

end Strichartz.Free.Stability.SixProbe.RadialLine
