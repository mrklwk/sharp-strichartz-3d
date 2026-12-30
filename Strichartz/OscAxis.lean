module

public import Strichartz.OscAxisDefs
import all Strichartz.OscAxisDefs
public import Strichartz.OscFlow
import all Strichartz.OscFlow
public import Strichartz.OscCircle
import all Strichartz.OscCircle

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The weighted pairing of two propagated line generators. Translation
eliminates the center and a complex Gaussian integral evaluates the
remaining quadratic polynomial in the spatial coordinate. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock Line.Fock.Basis

private def slope (a : ℂ) (t : ℝ) := (↑(scale a):ℂ) / denom a t

private def weight (a : ℂ) (t : ℝ) := Complex.ofReal ((193/100)*(nu a t)^2)

private def lin (a : ℂ) (t : ℝ) (x u : ℂ) :=
  conj (slope a t) * conj x + slope a t * u

private def shiftTerm (a : ℂ) (t : ℝ) (x u : ℂ) :=
  -(OscTime.ρ a t*u^2 + conj (OscTime.ρ a t)*(conj x)^2)/2

private def integrand (a : ℂ) (t : ℝ) (x u : ℂ) (r : ℝ) :=
  Complex.exp (-weight a t * (r:ℂ)^2 + lin a t x u * ↑r + shiftTerm a t x u)

variable {a : ℂ} (ha : 0 < a.re)

include ha in
private theorem slope_abs (t : ℝ) :
    conj (slope a t) * slope a t = 2 * (↑(nu a t):ℂ)^2 := by
  rw [Complex.conj_mul',slope,norm_div,Complex.norm_real,Real.norm_of_nonneg (scale_pos ha).le,
    ← Complex.ofReal_pow,div_pow,Line.Fock.scale_sq ha,← Complex.ofReal_pow,nu_sq ha,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

include ha in
private theorem slope_sq (t : ℝ) :
    slope a t ^ 2 = 2 * (↑(nu a t):ℂ)^2 * OscTime.ρ a t := by
  have h : conj (slope a t) * OscTime.ρ a t = slope a t := by
    change conj ((↑(scale a):ℂ) / denom a t) * (conj (denom a t) / denom a t) = _
    rw [map_div₀,Complex.conj_ofReal,slope]
    have hn : conj (denom a t) ≠ 0 := (map_ne_zero _).mpr (Line.Fock.Basis.denom_ne ha t)
    field_simp
  rw [← slope_abs ha,mul_right_comm,h,sq]

include ha in
private theorem axis_constant (t : ℝ) (x u : ℂ) :
    shiftTerm a t x u - (lin a t x u)^2 / (4 * -weight a t) = axis a t x u := by
  have hc : conj (slope a t)^2 = 2 * (↑(nu a t):ℂ)^2 * conj (OscTime.ρ a t) := by
    simpa only [map_pow,map_mul,map_ofNat,Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) (slope_sq ha t)
  have hm : 2 * (conj (slope a t) * conj x) * (slope a t * u) =
      2 * (2 * (↑(nu a t):ℂ)^2) * (conj x * u) := by
    rw [← slope_abs ha]
    ring
  rw [lin,add_sq,hm,mul_pow,mul_pow,hc,slope_sq ha]
  unfold shiftTerm weight axis Projection.Schur.y
  have hn : (↑(nu a t):ℂ) ≠ 0 := by exact_mod_cast (nu_pos ha t).ne'
  push_cast
  field_simp
  ring

private theorem axis_ae (c : ℂ) (t : ℝ) (x u : ℂ) :
    axisPair ha c t x u =ᵐ[volume] (fun s : ℝ =>
      (↑(nu a t / √π):ℂ) * integrand a t x u (s - Basis.center a c t)) := by
  filter_upwards [flow_shift ha c x t,flow_shift ha c u t,flow_ground_sq ha c t]
    with s hx hu hg
  rw [axisPair,hx,hu,map_mul,← Complex.exp_conj,mul_mul_mul_comm,Complex.conj_mul',
    ← Complex.ofReal_pow,hg,Complex.ofReal_mul,Complex.ofReal_exp,attenuation,
    Complex.ofReal_exp]
  rw [mul_assoc (↑(nu a t / √π):ℂ),mul_left_comm (Complex.exp _),
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,integrand]
  congr 2
  have hr : OscTime.ρ a t = conj (denom a t) / denom a t := rfl
  simp only [weight,lin,slope,shiftTerm,hr,map_sub,map_div₀,map_pow,map_mul,
    Complex.conj_ofReal,map_ofNat,starRingEnd_self_apply,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

include ha in
private theorem neg_weight (t : ℝ) : (-weight a t).re < 0 := by
  rw [Complex.neg_re,neg_lt_zero,weight,Complex.ofReal_re]
  have := nu_pos ha t
  positivity

theorem axis_integral (c : ℂ) (t : ℝ) (x u : ℂ) :
    (∫ s, axisPair ha c t x u s) = (↑(nu a t / √π):ℂ) *
      ((π:ℂ) / ↑((193/100)*(nu a t)^2:ℝ))^(1/2:ℂ) * Complex.exp (axis a t x u) := by
  erw [integral_congr_ae (axis_ae ha c t x u),integral_const_mul (↑(nu a t / √π):ℂ) (fun s : ℝ =>
      integrand a t x u (s - Basis.center a c t)),
    integral_sub_right_eq_self (integrand a t x u)]
  unfold integrand
  rw [integral_cexp_quadratic (neg_weight ha t),neg_neg,axis_constant ha,← mul_assoc]
  rfl

theorem axis_integrable (c : ℂ) (t : ℝ) (x u : ℂ) :
    Integrable (axisPair ha c t x u) := by
  have hi : Integrable (integrand a t x u) :=
    integrable_cexp_quadratic' (neg_weight ha t) _ _
  exact ((hi.comp_sub_right (Basis.center a c t)).const_mul (↑(nu a t / √π):ℂ)).congr (axis_ae ha c t x u).symm

end Strichartz.Free.Gauss.Signed.Coordinates
