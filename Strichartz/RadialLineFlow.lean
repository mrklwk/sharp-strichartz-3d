module

public import Strichartz.RadialLineSeries
import all Strichartz.RadialLineSeries
public import Strichartz.HermiteFlowFormula
import all Strichartz.HermiteFlowFormula

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual free evolution of the squeezed line disk. The only scalar
phase is the propagated normalized ground state; every even Hermite mode
has the physical phase `rho^n`. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis Gauss.OscTime RadialWitness

/-- Scalar phase of the normalized line ground state under free evolution. -/
def groundPhase {a : ℂ} (ha : 0<a.re) (t : ℝ) : ℂ :=
  (↑‖Gauss.Line.Fock.packet (Gauss.Line.Fock.Basis.width_pos ha t) 0‖:ℂ) /
    (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ) * (amp a/amp (a/denom a t))

theorem packet_flow_zero {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    lineFlow t (Gauss.Line.Fock.packet ha 0)=
      (amp a/amp (a/denom a t)) • Gauss.Line.Fock.packet (Gauss.Line.Fock.Basis.width_pos ha t) 0 := by
  apply Lp.ext
  filter_upwards [packet_flow ha 0 t,
    Gauss.Line.Fock.packet_ae (Gauss.Line.Fock.Basis.width_pos ha t) 0,
    Lp.coeFn_smul (amp a/amp (a/denom a t))
      (Gauss.Line.Fock.packet (Gauss.Line.Fock.Basis.width_pos ha t) 0)] with x hx hy hz
  rw [hx,hz,Pi.smul_apply,smul_eq_mul,hy,Gauss.Line.Fock.kernel]
  simp only [zero_mul,zero_pow (by norm_num : 2≠0),mul_zero,zero_div,zero_sub,add_zero]
  congr 2
  ring

theorem ground_flow {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    lineFlow t (unitPacket ha 0)=groundPhase ha t •
      unitPacket (Gauss.Line.Fock.Basis.width_pos ha t) 0 := by
  have he : lineFlow t ((↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ • Gauss.Line.Fock.packet ha 0)=
      (↑‖Gauss.Line.Fock.packet ha 0‖:ℂ)⁻¹ • lineFlow t (Gauss.Line.Fock.packet ha 0) :=
    map_smul (DimFlow.evolve t) _ _
  rw [unitPacket,he,packet_flow_zero,unitPacket,smul_smul,smul_smul]
  have hn : (↑‖Gauss.Line.Fock.packet (Gauss.Line.Fock.Basis.width_pos ha t) 0‖:ℂ)≠0 := by
    exact_mod_cast packet_ne (Gauss.Line.Fock.Basis.width_pos ha t) 0
  congr 1
  rw [groundPhase]
  field_simp

theorem groundPhase_norm {a : ℂ} (ha : 0<a.re) (t : ℝ) : ‖groundPhase ha t‖=1 := by
  have hn := congrArg norm (ground_flow ha t)
  rw [lineFlow_norm,norm_smul,(unit_width ha 0).1,
    (unit_width (Gauss.Line.Fock.Basis.width_pos ha t) 0).1,mul_one] at hn
  exact hn.symm

theorem scale_evolution {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    scale (a/denom a t)=√2*nu a t := by
  rw [scale,width_re ha,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
    Real.sqrt_sq (nu_pos ha t).le]

theorem hermite_flow {a : ℂ} (ha : 0<a.re) (t : ℝ) (n : ℕ) :
    lineFlow t (h ha n)=(groundPhase ha t*modePhase a t^n) •
      h (Gauss.Line.Fock.Basis.width_pos ha t) n := by
  have hf := shifted_flow_hermite ha 0 t n
  simp only [shifted_origin,shift_zero,ground_flow,center,Complex.zero_re,Complex.zero_im,
    zero_div,zero_mul,zero_add,mul_zero,sub_zero] at hf
  apply Lp.ext
  filter_upwards [hf,hermite_basis (Gauss.Line.Fock.Basis.width_pos ha t) n,
    Lp.coeFn_smul (groundPhase ha t) (unitPacket (Gauss.Line.Fock.Basis.width_pos ha t) 0),
    Lp.coeFn_smul (groundPhase ha t*modePhase a t^n) (h (Gauss.Line.Fock.Basis.width_pos ha t) n)]
    with x hx hy hg hh
  rw [hx,hg,hh,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,hy]
  have hp : (↑((realHermite n).eval (nu a t*x)):ℂ)=
      aeval ((↑(scale (a/denom a t)):ℂ)*(x:ℂ)) (hermite n) := by
    rw [realHermite_eval,←hermite_real_cast,scale_evolution ha]
    push_cast
    congr 1
    ring
  rw [hp]
  ring

/-- Signed even modes rotate by the actual quadratic Gaussian phase. -/
theorem mode_flow {a : ℂ} (ha : 0<a.re) (t : ℝ) (n : ℕ) :
    lineFlow t (mode ha n)=(groundPhase ha t*ρ a t^n) •
      mode (Gauss.Line.Fock.Basis.width_pos ha t) n := by
  have he : lineFlow t ((-1:ℂ)^n • h ha (2*n))=
      (-1:ℂ)^n • lineFlow t (h ha (2*n)) := map_smul (DimFlow.evolve t) _ _
  rw [mode,he,hermite_flow,mode,smul_smul,smul_smul,pow_mul,modePhase_sq ha]
  congr 1
  ring

/-- The entire actual line disk evolves by rotating its disk coordinate. -/
theorem disk_flow {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (t : ℝ) :
    lineFlow t (disk ha hz)=groundPhase ha t •
      disk (Gauss.Line.Fock.Basis.width_pos ha t) (phase_disk_range ha hz t) := by
  let L : LineH →L[ℂ] LineH := (DimFlow.evolve t).toContinuousLinearEquiv.toContinuousLinearMap
  have hs := (disk_hasSum ha hz).mapL L
  have ht := (disk_hasSum (Gauss.Line.Fock.Basis.width_pos ha t)
    (phase_disk_range ha hz t)).const_smul (groundPhase ha t)
  apply hs.unique
  refine ht.congr_fun fun n => ?_
  change lineFlow t (((factor n:ℂ)*z^n) • mode ha n)=_
  rw [show lineFlow t (((factor n:ℂ)*z^n) • mode ha n)=
    ((factor n:ℂ)*z^n) • lineFlow t (mode ha n) from map_smul (DimFlow.evolve t) _ _,
    mode_flow,smul_smul,smul_smul,mul_pow]
  congr 1
  ring

end Strichartz.Free.Stability.SixProbe.RadialLine
