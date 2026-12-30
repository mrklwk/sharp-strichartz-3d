module

public import Strichartz.RadialCovariance30WidthInverse
import all Strichartz.RadialCovariance30WidthInverse
public import Strichartz.RadialCovariance30WeylPlane
import all Strichartz.RadialCovariance30WeylPlane
public import Strichartz.RadialWitnessPurePhase
import all Strichartz.RadialWitnessPurePhase
public import Strichartz.RadialLineFlow
import all Strichartz.RadialLineFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The physical free groups preserve every line and planar Gaussian test. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss Gauss.Line.Fock Gauss.Line.Fock.Basis Stability.SixProbe

private theorem pure_amplitude_ne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] {a C : ℂ} {f : Lp ℂ 2 (volume : Measure E)} (hn : ‖f‖=1)
    (hf : ∀ᵐ x ∂volume, f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) : C≠0 := by
  intro hC
  have hz : f=0 := by
    apply Lp.ext
    filter_upwards [hf,Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h₁ h₂
    have h₃ : f x=0 := by simpa only [hC,zero_mul] using h₁
    exact h₃.trans h₂.symm
  simpa [hz] using hn

theorem line_pure_width_flow {a C : ℂ} {f : LineH} (ha : 0<a.re) (hn : ‖f‖=1)
    (hf : ∀ᵐ x ∂volume, f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    Width (a/denom a t) (lineFlow t f) := by
  have hp : ∀ᵐ x : ℝ ∂volume, f x=C*Complex.exp (-a*(x:ℂ)^2/2) := by
    filter_upwards [hf] with x hx
    have he : (↑‖x‖:ℂ)^2=(x:ℂ)^2 := by
      exact_mod_cast (show ‖x‖^2=x^2 by rw [Real.norm_eq_abs,sq_abs])
    simpa only [he] using hx
  obtain ⟨z,hz,he⟩ := RadialLine.pure_line_phase ha hn hp
  rw [he]
  change Width _ (DimFlow.evolve t (z • unitPacket ha 0))
  rw [map_smul]
  change Width _ (z • lineFlow t (unitPacket ha 0))
  rw [RadialLine.ground_flow,smul_smul]
  exact width_phase (unit_width (Gauss.Line.Fock.Basis.width_pos ha t) 0)
    (by rw [norm_mul,hz,RadialLine.groundPhase_norm,one_mul])

theorem plane_pure_width_flow {a C : ℂ} {f : PlaneH} (ha : 0<a.re) (hn : ‖f‖=1)
    (hf : ∀ᵐ x ∂volume, f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)) (t : ℝ) :
    Width (a/denom a t) (planeFlow t f) := by
  have hC := pure_amplitude_ne hn hf
  refine ⟨by rw [planeFlow_norm,hn],Gauss.Line.Fock.Basis.width_pos ha t,
    C/denom a t,0,div_ne_zero hC (denom_ne ha t),?_⟩
  simpa only [_root_.zero_apply,add_zero] using RadialWitness.gaussian_flow_ae ha hf t

theorem width_line_flow {a : ℂ} {f : LineH} (hf : Width a f) (t : ℝ) :
    Width (a/denom a t) (lineFlow t f) := by
  obtain ⟨y,p,C,hC,hw,hp⟩ := width_center hf
  have he := line_pure_width_flow hf.2.1 hw.1 hp t
  rw [line_weyl_flow,← boostPhase_line] at he
  have h := width_weyl_symm (width_of_phase he (boostPhase_norm t p)) (y+2*t*p) p
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

theorem width_plane_flow {a : ℂ} {f : PlaneH} (hf : Width a f) (t : ℝ) :
    Width (a/denom a t) (planeFlow t f) := by
  obtain ⟨y,p,C,hC,hw,hp⟩ := width_center hf
  have he := plane_pure_width_flow hf.2.1 hw.1 hp t
  rw [plane_weyl_flow] at he
  have h := width_weyl_symm (width_of_phase he (boostPhase_norm t p)) (y+(2*t) • p) p
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

end Strichartz.Free.RadialCovariance
