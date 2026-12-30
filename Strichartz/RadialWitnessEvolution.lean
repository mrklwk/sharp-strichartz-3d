module

public import Strichartz.RadialWitnessFlow
import all Strichartz.RadialWitnessFlow
public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Free evolution rotates the physical planar radial disk

The width algebra is exact for every admissible complex Gaussian width.
The physical propagation statement is for a Gaussian centered at the
origin with no linear phase; coordinate covariance is a separate step. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss Gauss.Line.Fock.Basis Gauss.OscTime

def diskWidth (a z : ℂ) := a+2*(a.re:ℂ)*z/(1-z)

theorem diskWidth_fraction (a : ℂ) {z : ℂ} (hz : 1-z≠0) :
    diskWidth a z=(a+conj a*z)/(1-z) := by
  rw [diskWidth]
  apply (eq_div_iff hz).mpr
  have hh := Complex.add_conj a
  push_cast at hh
  field_simp
  linear_combination -z*hh

theorem phase_disk_range {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (t : ℝ) :
    ‖ρ a t*z‖<1 := by
  rw [norm_mul,ρ_norm ha,one_mul]
  exact hz

private theorem disk_denom_ne {z : ℂ} (hz : ‖z‖<1) : 1-z≠0 := by
  intro he
  have hz1 : z=1 := (sub_eq_zero.mp he).symm
  simp [hz1] at hz

theorem diskWidth_pos {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    0<(diskWidth a z).re := by
  have hd := direction.decay_pos ha hz
  have he : diskWidth a z=a-2*direction.A a.re z := by
    rw [diskWidth,direction_A]
    ring
  rw [he]
  simpa only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,
    sub_zero] using hd

theorem diskWidth_denominator {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (t : ℝ) :
    (1-z)*denom (diskWidth a z) t=denom a t*(1-ρ a t*z) := by
  have hd := denom_ne ha t
  have hz0 := disk_denom_ne hz
  rw [diskWidth_fraction a hz0,ρ]
  change (1-z)*denom ((a+conj a*z)/(1-z)) t=
    denom a t*(1-conj (denom a t)/denom a t*z)
  have hcancel : denom a t*(1-conj (denom a t)/denom a t*z)=
      denom a t-conj (denom a t)*z := by field_simp
  rw [hcancel]
  change (1-z)*(1+2*Complex.I*(t:ℂ)*((a+conj a*z)/(1-z))) =
    denom a t-conj (denom a t)*z
  simp only [denom,map_add,map_one,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  field_simp
  ring

theorem diskWidth_evolution {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (t : ℝ) :
    diskWidth a z/denom (diskWidth a z) t =
      diskWidth (a/denom a t) (ρ a t*z) := by
  have hd := denom_ne ha t
  have hc : conj (denom a t)≠0 := by simpa using hd
  have hz0 := disk_denom_ne hz
  have hw0 := disk_denom_ne (phase_disk_range ha hz t)
  have he := diskWidth_denominator ha hz t
  rw [diskWidth_fraction a hz0,diskWidth_fraction (a/denom a t) hw0]
  have hn : a/denom a t+conj (a/denom a t)*(ρ a t*z)=(a+conj a*z)/denom a t := by
    rw [map_div₀,ρ]
    change a/denom a t+conj a/conj (denom a t)*(conj (denom a t)/denom a t*z)=_
    field_simp
  rw [diskWidth_fraction a hz0] at he
  rw [hn,div_div,div_div,he]

theorem diskWidth_amplitude {a z C : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (t : ℝ) :
    (C/(1-z))/denom (diskWidth a z) t=(1-ρ a t*z)⁻¹*(C/denom a t) := by
  rw [div_div,diskWidth_denominator ha hz t,div_mul_eq_div_div]
  ring

/-- The initial physical radial disk is a Gaussian of the computed width. -/
theorem disk_gaussian_ae {a C z : ℂ} {p : PlaneH}
    (ha : 0<a.re) (h : centered p a.re 0) (hz : ‖z‖<1)
    (hp : ∀ᵐ x ∂volume, p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) :
    ∀ᵐ x ∂volume, disk p a.re 0 z x=C/(1-z)*
      Complex.exp (-diskWidth a z*(↑‖x‖:ℂ)^2/2) := by
  filter_upwards [disk_ae h ha hz,hp] with x hd hp'
  rw [hd,hp',sub_zero]
  rw [mul_assoc,mul_assoc,← Complex.exp_add]
  have he : -a*(↑‖x‖:ℂ)^2/2 + -((a.re:ℂ)*z/(1-z))*(↑‖x‖:ℂ)^2 =
      -diskWidth a z*(↑‖x‖:ℂ)^2/2 := by unfold diskWidth; ring
  rw [he]
  ring

private theorem disk_flow_scalar (u w D r : ℂ) :
    (1-w)⁻¹ * D * Complex.exp (-diskWidth u w * r^2/2) =
      (1-w)⁻¹ * (D * Complex.exp (-u*r^2/2)) *
        Complex.exp (-(u.re:ℂ)*w/(1-w)*r^2) := by
  rw [mul_assoc _ D, mul_assoc _ (D * _), mul_assoc D, ← Complex.exp_add]
  have he : -diskWidth u w * r^2/2 = -u*r^2/2 + -(u.re:ℂ)*w/(1-w)*r^2 := by
    unfold diskWidth
    ring
  rw [he]

set_option maxHeartbeats 600000 in
/-- Actual physical disk evolution, including its rational amplitude and phase. -/
theorem disk_flow_ae {a C z : ℂ} {p : PlaneH}
    (ha : 0<a.re) (h : centered p a.re 0) (hz : ‖z‖<1)
    (hp : ∀ᵐ x ∂volume, p x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    ∀ᵐ x ∂volume, planeFlow t (disk p a.re 0 z) x =
      (1-ρ a t*z)⁻¹ * planeFlow t p x * Complex.exp
        (-((a/denom a t).re:ℂ)*(ρ a t*z)/(1-ρ a t*z)*(↑‖x‖:ℂ)^2) := by
  have hd := gaussian_flow_ae (p := disk p a.re 0 z) (C := C/(1-z))
    (diskWidth_pos ha hz) (disk_gaussian_ae (p := p) (C := C) ha h hz hp) t
  have hg := gaussian_flow_ae (p := p) (C := C) ha hp t
  filter_upwards [hd,hg] with x hd' hg'
  refine hd'.trans ?_
  rw [diskWidth_amplitude ha hz t, diskWidth_evolution ha hz t, hg']
  exact disk_flow_scalar (a/denom a t) (ρ a t*z) (C/denom a t) (↑‖x‖)

end Strichartz.Free.Stability.SixProbe.RadialWitness
