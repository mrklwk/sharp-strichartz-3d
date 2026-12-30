module

public import Strichartz.RadialCovariance30Dilation
import all Strichartz.RadialCovariance30Dilation
public import Strichartz.RadialCovariance30Algebra
import all Strichartz.RadialCovariance30Algebra

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual line free evolution under a common quadratic phase. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss.Line.Fock Gauss.Line.Fock.Basis

def lineTransport (κ t : ℝ) (hd : timeDenom κ t≠0) : LineH →ₗᵢ[ℂ] LineH :=
  (chirp (κ/timeDenom κ t)).toLinearIsometry.comp
    ((dilate (inv_ne_zero hd)).comp (DimFlow.evolve (newTime κ t)).toLinearIsometry)

theorem lineTransport_ae (κ t : ℝ) (hd : timeDenom κ t≠0) (f : LineH) :
    ∀ᵐ x ∂volume, lineTransport κ t hd f x =
      chirpPhase (κ/timeDenom κ t) x*(Real.sqrt |(timeDenom κ t)⁻¹|:ℂ)*
        lineFlow (newTime κ t) f ((timeDenom κ t)⁻¹*x) := by
  filter_upwards [chirp_ae (κ/timeDenom κ t)
    (dilate (inv_ne_zero hd) (lineFlow (newTime κ t) f)),
    dilate_ae (inv_ne_zero hd) (lineFlow (newTime κ t) f)] with x h₁ h₂
  change chirpVector (κ/timeDenom κ t)
    (dilate (inv_ne_zero hd) (lineFlow (newTime κ t) f)) x=_
  change (dilate (inv_ne_zero hd) (lineFlow (newTime κ t) f)) x=_ at h₂
  rw [h₁,h₂]
  simp only [Module.finrank_self,pow_one,smul_eq_mul,mul_assoc]

theorem line_chirp_packet {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0) (z : ℂ) :
    lineFlow t (chirp κ (Gauss.Line.Fock.packet ha z)) =
      chirpAmplitude a κ t • lineTransport κ t hd (Gauss.Line.Fock.packet ha z) := by
  rw [chirp_packet]
  apply Lp.ext
  have hwarp := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd)).ae
    (packet_flow ha z (newTime κ t))
  filter_upwards [packet_flow (chirp_width_pos ha κ) z t,
    Lp.coeFn_smul (chirpAmplitude a κ t) (lineTransport κ t hd (Gauss.Line.Fock.packet ha z)),
    lineTransport_ae κ t hd (Gauss.Line.Fock.packet ha z),hwarp] with x h₁ h₂ h₃ h₄
  simp only [smul_eq_mul] at h₄
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]
  have hs : scale (a-Complex.I*κ)=scale a := by simp [scale]
  rw [hs,chirped_exponent ha κ t hd]
  have hp : chirpPhase (κ/timeDenom κ t) x=
      Complex.exp (↑(κ*x^2/(2*timeDenom κ t):ℝ)*Complex.I) := by
    rw [chirpPhase,Real.norm_eq_abs,sq_abs]
    congr 2
    ring
  rw [hp,add_sub_assoc,add_assoc,Complex.exp_add]
  rw [← chirpAmplitude_mul ha κ t hd]
  ring

/-- The covariance identity holds for every actual line L2 input. -/
theorem line_chirp_flow {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0) (f : LineH) :
    lineFlow t (chirp κ f)=chirpAmplitude a κ t • lineTransport κ t hd f := by
  let S : LineH →L[ℂ] LineH := (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap.comp
    (chirp κ).toLinearIsometry.toContinuousLinearMap
  let T : LineH →L[ℂ] LineH := chirpAmplitude a κ t • (lineTransport κ t hd).toContinuousLinearMap
  have he : S=T := packet_clm_ext S T ha (line_chirp_packet ha κ t hd)
  exact congrArg (fun L : LineH →L[ℂ] LineH => L f) he

theorem chirpAmplitude_norm {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0) :
    ‖chirpAmplitude a κ t‖=1 := by
  have he := congrArg norm (line_chirp_flow ha κ t hd (Gauss.Line.Fock.packet ha 0))
  rw [lineFlow_norm,LinearIsometryEquiv.norm_map,norm_smul,LinearIsometry.norm_map] at he
  have hn : ‖Gauss.Line.Fock.packet ha 0‖≠0 := packet_ne ha 0
  exact (mul_right_cancel₀ hn (by simpa only [one_mul] using he.symm))

theorem line_chirp_flow_norm (κ t : ℝ) (hd : timeDenom κ t≠0) (f : LineH) :
    ∀ᵐ x ∂volume, ‖lineFlow t (chirp κ f) x‖ =
      Real.sqrt |(timeDenom κ t)⁻¹| *‖lineFlow (newTime κ t) f ((timeDenom κ t)⁻¹*x)‖ := by
  have ha : 0<(1:ℂ).re := by norm_num
  rw [line_chirp_flow ha κ t hd]
  filter_upwards [Lp.coeFn_smul (chirpAmplitude 1 κ t) (lineTransport κ t hd f),
    lineTransport_ae κ t hd f] with x h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,norm_mul,chirpAmplitude_norm ha κ t hd,one_mul,
    norm_mul,norm_mul,chirpPhase_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end Strichartz.Free.RadialCovariance
