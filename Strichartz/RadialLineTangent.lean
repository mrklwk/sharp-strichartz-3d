module

public import Strichartz.RadialLinePower
import all Strichartz.RadialLinePower

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Convex power tangents at the physical line Gaussian. These are
actual spatial moment inequalities, including the fractional exponent. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock

theorem complex_power_tangent {q : ℝ} (hq : 2<q) (u p : ℂ) :
    q*‖p‖^(q-2)*(conj u*p).re-(q-1)*‖p‖^q≤‖u‖^q := by
  have hq0 : 0<q := by linarith
  have hq1 : q-1≠0 := by linarith
  have hconj : q.HolderConjugate (q/(q-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith : 1<q)).mpr rfl
  have hy := Real.young_inequality_of_nonneg (norm_nonneg u)
    (Real.rpow_nonneg (norm_nonneg p) (q-1)) hconj
  rw [←Real.rpow_mul (norm_nonneg p),show (q-1)*(q/(q-1))=q by field_simp] at hy
  have hy' := mul_le_mul_of_nonneg_left hy hq0.le
  have he : q*(‖u‖^q/q+‖p‖^q/(q/(q-1)))=‖u‖^q+(q-1)*‖p‖^q := by
    field_simp
  rw [he] at hy'
  have hi : (conj u*p).re≤‖u‖*‖p‖ := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm (conj u*p)
  have hb := mul_le_mul_of_nonneg_left hi
    (mul_nonneg hq0.le (Real.rpow_nonneg (norm_nonneg p) (q-2)))
  have hm : ‖p‖^(q-2)*‖p‖=‖p‖^(q-1) := by
    calc
      _ = ‖p‖^(q-2)*‖p‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [←Real.rpow_add_of_nonneg (norm_nonneg p) (by linarith) (by norm_num)]
        congr 1
        ring
  have hh : q*‖p‖^(q-2)*(‖u‖*‖p‖)=q*(‖u‖*‖p‖^(q-1)) := by
    rw [←hm]
    ring
  rw [hh] at hb
  linarith only [hb,hy']

/-- The exact spatial tangent, with its physical squeezed-Gaussian test. -/
theorem power_tangent (u : LineH) {a : ℂ} (ha : 0<a.re) {q : ℝ} (hq : 2<q)
    (hu : Integrable (fun x : ℝ => ‖u x‖^q)) :
    groundMoment ha q*(q*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-(q-1))≤
      ∫x : ℝ,‖u x‖^q := by
  let v := disk ha (powerRadius_range hq)
  let p := unitPacket ha 0
  have hi : Integrable (fun x : ℝ => (conj (u x)*v x).re) := by
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using (L2.integrable_inner (𝕜:=ℂ) u v).re
  have he : (∫x : ℝ,(conj (u x)*v x).re)=(⟪u,v⟫_ℂ).re := by
    rw [L2.inner_def]
    simpa only [RCLike.inner_apply', RCLike.re_eq_complex_re] using integral_re (L2.integrable_inner (𝕜:=ℂ) u v)
  have hp := ground_power_integrable ha (by linarith : 0<q)
  have hh : (∫x : ℝ,q*groundMoment ha q*(conj (u x)*v x).re-(q-1)*‖p x‖^q)≤
      ∫x : ℝ,‖u x‖^q := by
    apply integral_mono_ae ((hi.const_mul _).sub (hp.const_mul _)) hu
    have hv := powerVector_ae ha hq
    rw [powerVector_disk] at hv
    filter_upwards [hv,Lp.coeFn_smul (groundMoment ha q:ℂ) v] with x hx hy
    change ((groundMoment ha q:ℂ) • v) x=_ at hx
    rw [hy,Pi.smul_apply,smul_eq_mul] at hx
    have hre := congrArg Complex.re (congrArg (fun w : ℂ => conj (u x)*w) hx)
    rw [mul_left_comm,Complex.re_ofReal_mul,mul_left_comm,Complex.re_ofReal_mul] at hre
    have ht := complex_power_tangent hq (u x) (p x)
    change q*groundMoment ha q*(conj (u x)*v x).re-(q-1)*‖p x‖^q≤‖u x‖^q
    dsimp only [p] at ht ⊢
    rw [mul_assoc q,hre,←mul_assoc]
    exact ht
  rw [integral_sub (hi.const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he] at hh
  change q*groundMoment ha q*(⟪u,v⟫_ℂ).re-(q-1)*groundMoment ha q≤_ at hh
  convert hh using 1
  dsimp only [v]
  ring

/-- Cubing a nonnegative spatial moment keeps an explicit tangent. -/
theorem cube_tangent {x b : ℝ} (hx : 0≤x) (hb : 0≤b) :
    3*b^2*x-2*b^3≤x^3 := by
  have hh : 0≤(x-b)^2*(x+2*b) := by positivity
  nlinarith only [hh]

/-- The fractional spatial moment cubed gives the degree-ten tangent. -/
theorem power_cube_tangent (u : LineH) {a : ℂ} (ha : 0<a.re) {q : ℝ} (hq : 2<q)
    (hu : Integrable (fun x : ℝ => ‖u x‖^q)) :
    (groundMoment ha q)^3*(3*q*(⟪u,disk ha (powerRadius_range hq)⟫_ℂ).re-(3*q-1))≤
      (∫x : ℝ,‖u x‖^q)^3 := by
  have h1 := mul_le_mul_of_nonneg_left (power_tangent u ha hq hu)
    (show 0≤3*(groundMoment ha q)^2 by positivity)
  have h2 := cube_tangent (integral_nonneg (μ:=volume) fun x : ℝ => Real.rpow_nonneg (norm_nonneg (u x)) q)
    (groundMoment_pos ha (by linarith : 0<q)).le
  nlinarith only [h1,h2]

end Strichartz.Free.Stability.SixProbe.RadialLine
