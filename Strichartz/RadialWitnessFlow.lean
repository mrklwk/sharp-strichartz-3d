module

public import Strichartz.RadialWitnessSeries
import all Strichartz.RadialWitnessSeries
public import Strichartz.OscFlowPacket
import all Strichartz.OscFlowPacket
public import Strichartz.CubePlane
import all Strichartz.CubePlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact planar Gaussian evolution for the radial disk

The two line propagation formulas combine to eliminate the square-root
branch: the planar amplitude is the rational factor `(1+2ita)⁻¹`. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss.Line.Fock Gauss.Line.Fock.Basis

def planePacket {a : ℂ} (ha : 0<a.re) : PlaneH :=
  Cube.separatedInput (Gauss.Line.Fock.packet ha 0) (Gauss.Line.Fock.packet ha 0)

private theorem complex_norm_square (x : Plane₂) :
    (↑‖x‖:ℂ)^2=(x.ofLp.1:ℂ)^2+(x.ofLp.2:ℂ)^2 := by
  have hh := WithLp.prod_norm_sq_eq_of_L2 x
  simp only [Real.norm_eq_abs,sq_abs] at hh
  exact_mod_cast hh

theorem planePacket_ae {a : ℂ} (ha : 0<a.re) :
    ∀ᵐ x ∂volume, planePacket ha x = Complex.exp (-a*(↑‖x‖:ℂ)^2/2) := by
  have he := Cube.prodFn_congr (Gauss.Line.Fock.packet_ae ha 0) (Gauss.Line.Fock.packet_ae ha 0)
  filter_upwards [Cube.factor_ae (Gauss.Line.Fock.packet ha 0) (Gauss.Line.Fock.packet ha 0),he] with x hx he'
  change Gauss.Line.Fock.packet ha 0 x.ofLp.1 * Gauss.Line.Fock.packet ha 0 x.ofLp.2 =
    Gauss.Line.Fock.kernel a 0 x.ofLp.1 * Gauss.Line.Fock.kernel a 0 x.ofLp.2 at he'
  rw [planePacket,hx,he',Gauss.Line.Fock.kernel,Gauss.Line.Fock.kernel,zero_mul,zero_mul,add_zero,add_zero,
    ← Complex.exp_add,complex_norm_square]
  congr 1
  ring

theorem planar_amp_square {a : ℂ} (ha : 0<a.re) : amp a^2=2*(π:ℂ)/a := by
  have hn : a≠0 := by intro he; simp [he] at ha
  rw [amp,← Complex.cpow_mul_nat,show (1/2:ℂ)*(2:ℕ)=1 by norm_num,Complex.cpow_one]
  field_simp

theorem planar_amp_ratio {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    (amp a / amp (a/denom a t))^2=(denom a t)⁻¹ := by
  rw [div_pow,planar_amp_square ha,planar_amp_square (Gauss.Line.Fock.Basis.width_pos ha t)]
  have hn : a≠0 := by intro he; simp [he] at ha
  have hd := denom_ne ha t
  have hπ : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

theorem planePacket_flow {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    ∀ᵐ x ∂volume, planeFlow t (planePacket ha) x =
      (denom a t)⁻¹ * Complex.exp (-(a/denom a t)*(↑‖x‖:ℂ)^2/2) := by
  rw [planePacket,Cube.flow_factor]
  have he := Cube.prodFn_congr (packet_flow ha 0 t) (packet_flow ha 0 t)
  filter_upwards [Cube.factor_ae (lineFlow t (Gauss.Line.Fock.packet ha 0)) (lineFlow t (Gauss.Line.Fock.packet ha 0)),he]
    with x hx he'
  change lineFlow t (Gauss.Line.Fock.packet ha 0) x.ofLp.1 * lineFlow t (Gauss.Line.Fock.packet ha 0) x.ofLp.2 = _ at he'
  rw [hx,he',Cube.prodFn]
  simp only [zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_div,zero_sub,add_zero]
  rw [mul_mul_mul_comm,← sq,planar_amp_ratio ha t,← Complex.exp_add,complex_norm_square]
  congr 2
  ring

/-- Actual physical propagation of a centered planar Gaussian of complex width. -/
theorem gaussian_flow_ae {a C : ℂ} {p : PlaneH} (ha : 0<a.re)
    (hp : ∀ᵐ x ∂volume, p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    ∀ᵐ x ∂volume, planeFlow t p x =
      C/(denom a t)*Complex.exp (-(a/denom a t)*(↑‖x‖:ℂ)^2/2) := by
  have he : p=C • planePacket ha := by
    apply Lp.ext
    filter_upwards [hp,planePacket_ae ha,Lp.coeFn_smul C (planePacket ha)] with x hx hp' hc
    rw [hx,hc,Pi.smul_apply,smul_eq_mul,hp']
  have hl : planeFlow t (C • planePacket ha)=C • planeFlow t (planePacket ha) :=
    map_smul (DimFlow.evolve t) C (planePacket ha)
  rw [he,hl]
  filter_upwards [Lp.coeFn_smul C (planeFlow t (planePacket ha)),planePacket_flow ha t] with x hx ht
  rw [hx,Pi.smul_apply,smul_eq_mul,ht]
  ring

end Strichartz.Free.Stability.SixProbe.RadialWitness
