module

public import Strichartz.RadialLineGaussian
import all Strichartz.RadialLineGaussian
public import Strichartz.RadialWitnessRotation
import all Strichartz.RadialWitnessRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The line disk tensors to the already identified planar disk. This
proves the exact line norm without a fractional binomial summation. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis RadialWitness

theorem packet_norm_four {a : ℂ} (ha : 0<a.re) :
    ‖Gauss.Line.Fock.packet ha 0‖^4=π/a.re := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,packet_sq]
  simp only [Complex.zero_re,zero_pow (by norm_num : 2≠0),mul_zero,exp_zero,one_mul,
    Gauss.Line.Fock.mass,Real.sq_sqrt (div_nonneg pi_pos.le ha.le)]

theorem amplitude_sq {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)/conj (bridge a (diskWidth a z)))^2 =
      (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹^2*(1-z)⁻¹ := by
  have hn : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)≠0 := by exact_mod_cast packet_ne ha 0
  have hr : (a.re:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hz0 : 1-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    simp [he'] at hz
  have hN : (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)^4=(π:ℂ)/(a.re:ℂ) := by
    exact_mod_cast packet_norm_four ha
  have hw := congrArg (starRingEnd ℂ) (width_pair ha hz)
  simp only [map_add,map_div₀,map_sub,map_one,map_mul,map_ofNat,Complex.conj_ofReal,
    starRingEnd_self_apply] at hw
  rw [div_pow,←map_pow,bridge_sq,map_div₀,Complex.conj_ofReal,map_div₀,map_ofNat,
    map_add,starRingEnd_self_apply,hw]
  field_simp
  have hh := (eq_div_iff hr).mp hN
  linear_combination hh

theorem square_packet {a : ℂ} (ha : 0<a.re) (C : ℂ) :
    lineSquare (C • Gauss.Line.Fock.packet ha 0)=C^2 • planePacket ha := by
  simp only [lineSquare,planePacket,Cube.separatedInput,←ProductL2.tensorMap_apply,
    map_smul,LinearMap.smul_apply,smul_smul,sq]

theorem ground_square_ae {a : ℂ} (ha : 0<a.re) :
    ∀ᵐ x : Plane₂ ∂volume, lineSquare (unitPacket ha 0) x =
      (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹^2 *
        Complex.exp (-a*(↑‖x‖:ℂ)^2/2) := by
  rw [unitPacket,square_packet]
  filter_upwards [Lp.coeFn_smul ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹^2) (planePacket ha),
    planePacket_ae ha] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy]

theorem ground_square_centered {a : ℂ} (ha : 0<a.re) :
    centered (lineSquare (unitPacket ha 0)) a.re 0 := by
  apply pure_gaussian_centered ha _ (ground_square_ae ha)
  rw [lineSquare_norm,(unit_width ha 0).1,mul_one]

theorem disk_square {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    lineSquare (disk ha hz)=RadialWitness.disk (lineSquare (unitPacket ha 0)) a.re 0 z := by
  have hd := disk_gaussian_ae ha (ground_square_centered ha) hz (ground_square_ae ha)
  rw [disk,square_packet,amplitude_sq ha hz]
  apply Lp.ext
  filter_upwards [hd,Lp.coeFn_smul
    ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹^2*(1-z)⁻¹)
    (planePacket (diskWidth_pos ha hz)),planePacket_ae (diskWidth_pos ha hz)] with x hx hy hh
  rw [hy,Pi.smul_apply,smul_eq_mul,hh,hx]
  ring

/-- The exact fourth power of the physical squeezed line norm. -/
theorem disk_norm_four {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    ‖disk ha hz‖^4=(1-‖z‖^2)⁻¹ := by
  have h := RadialWitness.disk_norm_sq (ground_square_centered ha) ha hz
  rw [←disk_square ha hz,lineSquare_norm,←sq,←pow_mul] at h
  exact h

/-- The exact squared norm, equivalently `(1-|z|²)^(-1/2)`. -/
theorem disk_norm_sq {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    ‖disk ha hz‖^2=(√(1-‖z‖^2))⁻¹ := by
  have h := congrArg Real.sqrt (disk_norm_four ha hz)
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_inv] at h
  exact h

end Strichartz.Free.Stability.SixProbe.RadialLine
