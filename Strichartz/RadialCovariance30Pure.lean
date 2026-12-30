module

public import Strichartz.RadialCovariance30WidthFlow
import all Strichartz.RadialCovariance30WidthFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pure Gaussian shape is preserved by the physical chirp and free group. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.RadialCovariance
open Gauss Gauss.Line.Fock Gauss.Line.Fock.Basis Stability.SixProbe

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Pure (a : ℂ) (f : DimFlow.Input E) : Prop :=
  ∃ C : ℂ, C≠0 ∧ ∀ᵐ x ∂volume, f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2)

theorem Pure.width {a : ℂ} {f : DimFlow.Input E} (hf : Pure a f) (ha : 0<a.re) (hn : ‖f‖=1) :
    Width a f := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨hn,ha,C,0,hC,by simpa only [_root_.zero_apply,add_zero] using h⟩

theorem Pure.chirp {a : ℂ} {f : DimFlow.Input E} (hf : Pure a f) (κ : ℝ) :
    Pure (a-Complex.I*κ) (chirp κ f) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [chirp_ae κ f,h] with x h₁ h₂
  change chirpVector κ f x=_
  rw [h₁,h₂,chirpPhase,mul_left_comm (Complex.exp _) C,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem width_center_pure {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) :
    ∃ y p : E, Pure a (weyl y p f) := by
  obtain ⟨y,p,C,hC,_,h⟩ := width_center hf
  exact ⟨y,p,C,hC,h⟩

theorem Pure.lineFlow {a : ℂ} {f : LineH} (hf : Pure a f) (ha : 0<a.re) (t : ℝ) :
    Pure (a/denom a t) (Strichartz.Free.lineFlow t f) := by
  obtain ⟨C,hC,h⟩ := hf
  have he : f=C • Gauss.Line.Fock.packet ha 0 := by
    apply Lp.ext
    filter_upwards [h,packet_ae ha 0,Lp.coeFn_smul C (Gauss.Line.Fock.packet ha 0)]
      with x h₁ h₂ h₃
    have hn : (↑‖x‖:ℂ)^2=(x:ℂ)^2 := by
      exact_mod_cast (show ‖x‖^2=x^2 by rw [Real.norm_eq_abs,sq_abs])
    rw [h₁,h₃,Pi.smul_apply,smul_eq_mul,h₂,Gauss.Line.Fock.kernel,hn]
    simp
  rw [he]
  change Pure _ (DimFlow.evolve t (C • Gauss.Line.Fock.packet ha 0))
  rw [map_smul]
  change Pure _ (C • Strichartz.Free.lineFlow t (Gauss.Line.Fock.packet ha 0))
  rw [RadialLine.packet_flow_zero,smul_smul]
  refine ⟨C*(amp a/amp (a/denom a t)),mul_ne_zero hC
    (div_ne_zero (packet_amp_ne ha) (packet_amp_ne (Gauss.Line.Fock.Basis.width_pos ha t))),?_⟩
  filter_upwards [packet_ae (Gauss.Line.Fock.Basis.width_pos ha t) 0,
    Lp.coeFn_smul (C*(amp a/amp (a/denom a t)))
      (Gauss.Line.Fock.packet (Gauss.Line.Fock.Basis.width_pos ha t) 0)] with x h₁ h₂
  have hn : (↑‖x‖:ℂ)^2=(x:ℂ)^2 := by
    exact_mod_cast (show ‖x‖^2=x^2 by rw [Real.norm_eq_abs,sq_abs])
  rw [h₂,Pi.smul_apply,smul_eq_mul,h₁,Gauss.Line.Fock.kernel,hn]
  simp

theorem Pure.planeFlow {a : ℂ} {f : PlaneH} (hf : Pure a f) (ha : 0<a.re) (t : ℝ) :
    Pure (a/denom a t) (Strichartz.Free.planeFlow t f) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C/denom a t,div_ne_zero hC (denom_ne ha t),RadialWitness.gaussian_flow_ae ha h t⟩

end Strichartz.Free.RadialCovariance
