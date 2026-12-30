module

public import Strichartz.RadialLineFlow
import all Strichartz.RadialLineFlow
public import Strichartz.RadialLineNormalized
import all Strichartz.RadialLineNormalized
public import Mathlib.Analysis.MeanInequalities
import all Mathlib.Analysis.MeanInequalities

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Gaussian power moments and their physical radial test vectors.
The normalization is identified by the ground-state pairing, avoiding
any unproved choice of a complex square-root branch. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis RadialWitness

variable {a : ℂ} (ha : 0<a.re)

theorem ground_ae : ∀ᵐ x : ℝ ∂volume,unitPacket ha 0 x=
    (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹*Complex.exp (-a*(x:ℂ)^2/2) := by
  filter_upwards [Lp.coeFn_smul (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹
    (Gauss.Line.Fock.packet ha 0),Gauss.Line.Fock.packet_ae ha 0] with x hx hy
  rw [unitPacket,hx,Pi.smul_apply,smul_eq_mul,hy,Gauss.Line.Fock.kernel,zero_mul,add_zero]

theorem ground_power_ae (q : ℝ) : ∀ᵐ x : ℝ ∂volume,‖unitPacket ha 0 x‖^q=
    ‖Gauss.Line.Fock.packet ha 0‖^(-q)*exp (-(q*a.re/2)*x^2) := by
  filter_upwards [ground_ae ha] with x hx
  rw [hx,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Complex.norm_exp]
  have he : (-a*(x:ℂ)^2/2).re=-a.re*x^2/2 := by
    simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,←Complex.ofReal_pow,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [he,Real.mul_rpow (by positivity) (exp_pos _).le,
    Real.inv_rpow (norm_nonneg _),←Real.rpow_neg (norm_nonneg _),
    Real.rpow_def_of_pos (exp_pos _),Real.log_exp]
  congr 2
  ring

def groundMoment (q : ℝ) : ℝ := ∫x : ℝ,‖unitPacket ha 0 x‖^q

theorem groundMoment_eq {q : ℝ} (hq : 0<q) :
    groundMoment ha q=‖Gauss.Line.Fock.packet ha 0‖^(2-q)*√(2/q) := by
  have hn : 0<‖Gauss.Line.Fock.packet ha 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (packet_ne ha 0))
  have hr : π/(q*a.re/2)=(π/a.re)*(2/q) := by field_simp
  have hN := packet_sq ha 0
  simp only [Complex.zero_re,zero_pow (by norm_num : 2≠0),mul_zero,exp_zero,one_mul,
    Gauss.Line.Fock.mass] at hN
  rw [groundMoment,integral_congr_ae (ground_power_ae ha q),integral_const_mul,integral_gaussian,
    hr,Real.sqrt_mul (div_nonneg pi_pos.le ha.le),←hN]
  rw [←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hn]
  congr 2
  norm_num
  ring

theorem groundMoment_pos {q : ℝ} (hq : 0<q) : 0<groundMoment ha q := by
  rw [groundMoment_eq ha hq]
  have hn : 0<‖Gauss.Line.Fock.packet ha 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (packet_ne ha 0))
  exact mul_pos (Real.rpow_pos_of_pos hn _) (sqrt_pos.mpr (div_pos (by norm_num) hq))

theorem ground_power_integrable {q : ℝ} (hq : 0<q) :
    Integrable (fun x : ℝ => ‖unitPacket ha 0 x‖^q) :=
  Integrable.of_integral_ne_zero (groundMoment_pos ha hq).ne'

def powerRadius (q : ℝ) : ℝ := (q-2)/q

theorem powerRadius_range {q : ℝ} (hq : 2<q) : ‖(powerRadius q:ℂ)‖<1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0≤powerRadius q from
    div_nonneg (by linarith) (by linarith))]
  rw [powerRadius,div_lt_one (by linarith : 0<q)]
  linarith

theorem powerRadius_width {q : ℝ} (hq : 2<q) :
    diskWidth a (powerRadius q:ℂ)=a+(q-2)*(a.re:ℂ) := by
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast (by linarith : q≠0)
  rw [diskWidth,powerRadius]
  push_cast
  field_simp
  ring

def powerVector {q : ℝ} (hq : 2<q) : LineH :=
  (↑(‖Gauss.Line.Fock.packet ha 0‖^(1-q)):ℂ) •
    Gauss.Line.Fock.packet (diskWidth_pos ha (powerRadius_range hq)) 0

theorem powerVector_ae {q : ℝ} (hq : 2<q) :
    ∀ᵐ x : ℝ ∂volume,powerVector ha hq x=
      (↑(‖unitPacket ha 0 x‖^(q-2)):ℂ)*unitPacket ha 0 x := by
  have hn : 0<‖Gauss.Line.Fock.packet ha 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (packet_ne ha 0))
  filter_upwards [Lp.coeFn_smul (↑(‖Gauss.Line.Fock.packet ha 0‖^(1-q)):ℂ)
    (Gauss.Line.Fock.packet (diskWidth_pos ha (powerRadius_range hq)) 0),
    Gauss.Line.Fock.packet_ae (diskWidth_pos ha (powerRadius_range hq)) 0,
    ground_power_ae ha (q-2),ground_ae ha] with x hx hy hp hg
  rw [powerVector,hx,Pi.smul_apply,smul_eq_mul,hy,Gauss.Line.Fock.kernel,zero_mul,add_zero,
    powerRadius_width hq,hp,hg,Complex.ofReal_mul,Complex.ofReal_exp]
  have hs : (↑(‖Gauss.Line.Fock.packet ha 0‖^(-(q-2))):ℂ)*
      (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹=(↑(‖Gauss.Line.Fock.packet ha 0‖^(1-q)):ℂ) := by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Real.rpow_neg_one,
      ←Real.rpow_add hn,show -(q-2)+(-1:ℝ)=1-q by ring]
  rw [mul_mul_mul_comm,hs,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem powerVector_ground {q : ℝ} (hq : 2<q) :
    ⟪unitPacket ha 0,powerVector ha hq⟫_ℂ=(groundMoment ha q:ℂ) := by
  rw [L2.inner_def,groundMoment,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [powerVector_ae ha hq] with x hx
  rw [RCLike.inner_apply',hx,mul_left_comm,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
  congr 1
  norm_num

/-- The power derivative is exactly the physical disk at `(q-2)/q`. -/
theorem powerVector_disk {q : ℝ} (hq : 2<q) :
    powerVector ha hq=(groundMoment ha q:ℂ) • disk ha (powerRadius_range hq) := by
  have hd : ⟪unitPacket ha 0,disk ha (powerRadius_range hq)⟫_ℂ=1 := by
    have hh := disk_gen ha (powerRadius_range hq) 0
    simp only [gen_zero,zero_pow (by norm_num : 2≠0),mul_zero,zero_div,Complex.exp_zero] at hh
    rw [←inner_conj_symm,hh,map_one]
  have hp := powerVector_ground ha hq
  rw [disk,inner_smul_right] at hd
  rw [powerVector,inner_smul_right] at hp
  have hne : ⟪unitPacket ha 0,Gauss.Line.Fock.packet (diskWidth_pos ha (powerRadius_range hq)) 0⟫_ℂ≠0 := by
    intro he
    rw [he,mul_zero] at hd
    exact zero_ne_one hd
  rw [powerVector,disk,smul_smul]
  congr 1
  apply mul_right_cancel₀ hne
  rw [mul_assoc,hd,mul_one]
  exact hp

end Strichartz.Free.Stability.SixProbe.RadialLine
