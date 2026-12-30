module

public import Strichartz.OscFlowPacket
import all Strichartz.OscFlowPacket

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Propagation of the shifted Hermite generating family in one dimension.
The phase quotient is determined algebraically. Unitarity determines the
ground density's normalizing constant after completing the real square. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem denom_conj (a : ℂ) (t : ℝ) :
    conj (denom a t) = denom a t - 4 * Complex.I * ↑t * ↑a.re := by
  apply Complex.ext <;>
    simp [denom_re,denom_im,Complex.mul_re,Complex.mul_im]
  ring

private def expo (a c x : ℂ) (t s : ℝ) :=
  -x^2/2 - (c + conj c)*x +
    (Complex.I * ↑t * ((c+x) * ↑(scale a))^2 / denom a t -
     (a / denom a t) * (↑s:ℂ)^2 / 2 + ((c+x) * ↑(scale a) / denom a t) * ↑s)

variable {a : ℂ} (ha : 0 < a.re)

private def prefactor (ha : 0 < a.re) (c : ℂ) (t : ℝ) :=
  (↑‖packet ha c‖:ℂ)⁻¹ * (amp a / amp (a / denom a t))

private theorem shift_raw (c x : ℂ) (t : ℝ) :
    ∀ᵐ s : ℝ ∂volume, lineFlow t (shift ha c x) s =
      prefactor ha c t * Complex.exp (expo a c x t s) := by
  have hlin (b : ℂ) (v : LineH) :
      lineFlow t (b • v) = b • lineFlow t v := map_smul (DimFlow.evolve t) b v
  let C := Complex.exp (-x^2/2 - (c+conj c)*x) * (↑‖packet ha c‖:ℂ)⁻¹
  rw [shift,smul_smul,hlin]
  filter_upwards [Lp.coeFn_smul C (lineFlow t (packet ha (c+x))),packet_flow ha (c+x) t]
    with s hs hp
  change (C • lineFlow t (packet ha (c+x))) s = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hp,prefactor,expo,
    Complex.exp_add (-x^2/2 - (c + conj c)*x)]
  unfold C
  ring

include ha in
private theorem expo_shift (c x : ℂ) (t s : ℝ) :
    expo a c x t s = expo a c 0 t s +
      ((↑(scale a):ℂ) / denom a t * (↑s - ↑(center a c t)) * x -
        conj (denom a t) / denom a t * x^2/2) := by
  have hs : (↑(scale a):ℂ)^2 = 2 * ↑a.re := by exact_mod_cast scale_sq ha
  have hd := denom_ne ha t
  unfold expo
  rw [denom_conj,mul_pow,mul_pow,hs]
  field_simp
  linear_combination 2*x * center_eq ha c t

theorem flow_shift (c x : ℂ) (t : ℝ) :
    ∀ᵐ s : ℝ ∂volume, lineFlow t (shift ha c x) s =
      lineFlow t (shift ha c 0) s * Complex.exp
        ((↑(scale a):ℂ) / denom a t * (↑s - ↑(center a c t)) * x -
          conj (denom a t) / denom a t * x^2/2) := by
  filter_upwards [shift_raw ha c x t,shift_raw ha c 0 t] with s hx hg
  rw [hx,hg,mul_assoc,← Complex.exp_add,expo_shift ha c x t s]

include ha in
private theorem expo_real (c : ℂ) (t s : ℝ) :
    2 * (expo a c 0 t s).re =
      (2 * (expo a c 0 t 0).re + nu a t ^ 2 * center a c t ^ 2) +
        (-(nu a t)^2 * (s-center a c t)^2) := by
  have h₁ : ((a / denom a t) * (↑s:ℂ)^2).re = nu a t ^ 2 * s^2 := by
    rw [← Complex.ofReal_pow,Complex.mul_re,width_re ha,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  have h₂ : ((c * ↑(scale a) / denom a t) * ↑s).re = nu a t ^ 2 * center a c t * s := by
    rw [Complex.mul_re,linear_re ha,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp only [expo,add_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_div,neg_zero,sub_zero,zero_add,Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,h₁,h₂]
  ring

private theorem normalize_density {f : LineH} (hn : ‖f‖ = 1)
    {K r m : ℝ} (hr : 0 < r)
    (h : ∀ᵐ s : ℝ ∂volume, ‖f s‖^2 = K * Real.exp (-r^2 * (s-m)^2)) :
    K = r / √π := by
  have he : (1:ℝ) = K * (√π/r) := by
    calc
      1 = ‖f‖^2 := by simp [hn]
      _ = ∫ s, K * Real.exp (-r^2 * (s-m)^2) := (norm_sq f).trans (integral_congr_ae h)
      _ = _ := by
        rw [integral_const_mul,integral_sub_right_eq_self (fun s => Real.exp (-r^2*s^2)),
          integral_gaussian,Real.sqrt_div pi_pos.le,Real.sqrt_sq hr.le]
  exact (eq_div_iff (Real.sqrt_pos.mpr pi_pos).ne').mpr (by
    rw [← mul_div_assoc] at he
    exact ((eq_div_iff hr.ne').mp he).symm.trans (one_mul _))

theorem flow_ground_sq (c : ℂ) (t : ℝ) :
    ∀ᵐ s : ℝ ∂volume, ‖lineFlow t (shift ha c 0) s‖^2 =
      nu a t / √π * Real.exp (-(nu a t)^2 * (s-center a c t)^2) := by
  let K := ‖prefactor ha c t‖^2 *
    Real.exp (2 * (expo a c 0 t 0).re + nu a t ^ 2 * center a c t ^ 2)
  have h : ∀ᵐ s : ℝ ∂volume, ‖lineFlow t (shift ha c 0) s‖^2 =
      K * Real.exp (-(nu a t)^2 * (s-center a c t)^2) := by
    filter_upwards [shift_raw ha c 0 t] with s hs
    rw [hs,norm_mul,mul_pow,Complex.norm_exp,← Real.exp_natCast_mul,Nat.cast_ofNat,
      expo_real ha,Real.exp_add,mul_assoc]
  have hu : ‖lineFlow t (shift ha c 0)‖ = 1 := by
    rw [lineFlow_norm,shift_zero,(unit_width ha c).1]
  rw [normalize_density hu (nu_pos ha t) h] at h
  exact h

end Strichartz.Free.Gauss.Line.Fock.Basis
