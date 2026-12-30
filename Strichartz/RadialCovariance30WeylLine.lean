module

public import Strichartz.RadialCovariance30Weyl
import all Strichartz.RadialCovariance30Weyl
public import Strichartz.RadialCovariance30Line
import all Strichartz.RadialCovariance30Line

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Center and boost covariance for every actual line L2 input. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss.Line.Fock Gauss.Line.Fock.Basis

def boostedLinear (a b : ℂ) (y p : ℝ) : ℂ := b+a*y+Complex.I*p

theorem weyl_packet {a : ℂ} (ha : 0<a.re) (y p : ℝ) (z : ℂ) :
    weyl y p (Gauss.Line.Fock.packet ha z)=
      Complex.exp (-a*(y:ℂ)^2/2-(z*(scale a:ℂ))*y) •
        Gauss.Line.Fock.packet ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)) := by
  have hn : (scale a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos ha).ne'
  apply Lp.ext
  have hw := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae (packet_ae ha z)
  filter_upwards [weyl_ae y p (Gauss.Line.Fock.packet ha z),hw,
    packet_ae ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)),
    Lp.coeFn_smul (Complex.exp (-a*(y:ℂ)^2/2-(z*(scale a:ℂ))*y))
      (Gauss.Line.Fock.packet ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)))]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,Pi.smul_apply,smul_eq_mul,h₃,modulationPhase,
    Gauss.Line.Fock.kernel,Gauss.Line.Fock.kernel,← Complex.exp_add,← Complex.exp_add]
  change Complex.exp ((↑(x*p):ℂ)*Complex.I+_)=_
  congr 1
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  unfold boostedLinear
  field_simp
  ring

theorem weyl_exponent {a : ℂ} (ha : 0<a.re) (b : ℂ) (t y p x : ℝ) :
    -a*(y:ℂ)^2/2-b*y+Complex.I*t*(boostedLinear a b y p)^2/denom a t -
      (a/denom a t)*(x:ℂ)^2/2+(boostedLinear a b y p/denom a t)*x =
    -(Complex.I*t*(p:ℂ)^2)+(p:ℂ)*x*Complex.I+Complex.I*t*b^2/denom a t -
      (a/denom a t)*(↑(x-(y+2*t*p)):ℂ)^2/2+(b/denom a t)*(↑(x-(y+2*t*p)):ℂ) := by
  have hd := denom_ne ha t
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold boostedLinear
  field_simp [hd]
  simp only [denom]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

theorem line_weyl_packet {a : ℂ} (ha : 0<a.re) (y p t : ℝ) (z : ℂ) :
    lineFlow t (weyl y p (Gauss.Line.Fock.packet ha z))=
      Complex.exp (-(Complex.I*t*(p:ℂ)^2)) •
        weyl (y+2*t*p) p (lineFlow t (Gauss.Line.Fock.packet ha z)) := by
  have hn : (scale a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos ha).ne'
  rw [weyl_packet]
  change DimFlow.evolve t (_ • _)=_
  rw [map_smul]
  apply Lp.ext
  have hw := (measurePreserving_sub_right volume (y+2*t*p)).quasiMeasurePreserving.ae
    (packet_flow ha z t)
  filter_upwards [Lp.coeFn_smul (Complex.exp (-a*(y:ℂ)^2/2-(z*(scale a:ℂ))*y))
      (lineFlow t (Gauss.Line.Fock.packet ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)))),
    packet_flow ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)) t,
    Lp.coeFn_smul (Complex.exp (-(Complex.I*t*(p:ℂ)^2)))
      (weyl (y+2*t*p) p (lineFlow t (Gauss.Line.Fock.packet ha z))),
    weyl_ae (y+2*t*p) p (lineFlow t (Gauss.Line.Fock.packet ha z)),hw]
    with x h₁ h₂ h₃ h₄ h₅
  change (Complex.exp (-a*(y:ℂ)^2/2-(z*(scale a:ℂ))*y) •
    lineFlow t (Gauss.Line.Fock.packet ha (boostedLinear a (z*(scale a:ℂ)) y p/(scale a:ℂ)))) x=_
  rw [h₁,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₂,h₄,h₅,
    div_mul_cancel₀ _ hn,modulationPhase]
  change _=Complex.exp _*(Complex.exp (↑(x*p)*Complex.I)*(_*Complex.exp _))
  have he := weyl_exponent ha (z*(scale a:ℂ)) t y p x
  calc
    _=(amp a/amp (a/denom a t))*Complex.exp
      (-a*(y:ℂ)^2/2-(z*(scale a:ℂ))*y+Complex.I*t*(boostedLinear a (z*(scale a:ℂ)) y p)^2/denom a t-
        (a/denom a t)*(x:ℂ)^2/2+(boostedLinear a (z*(scale a:ℂ)) y p/denom a t)*x) := by
      rw [mul_left_comm,← Complex.exp_add]
      congr 2
      ring
    _=_ := by
      rw [he]
      simp only [mul_left_comm (Complex.exp _) (amp a/amp (a/denom a t)),mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Exact all-input Galilean covariance in the physical line coordinates. -/
theorem line_weyl_flow (y p t : ℝ) (f : LineH) :
    lineFlow t (weyl y p f)=Complex.exp (-(Complex.I*t*(p:ℂ)^2)) •
      weyl (y+2*t*p) p (lineFlow t f) := by
  let S : LineH →L[ℂ] LineH := (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap.comp
    (weyl y p).toLinearIsometry.toContinuousLinearMap
  let T : LineH →L[ℂ] LineH := Complex.exp (-(Complex.I*t*(p:ℂ)^2)) •
    ((weyl (y+2*t*p) p).toLinearIsometry.toContinuousLinearMap.comp
      (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap)
  have ha : 0<(1:ℂ).re := by norm_num
  have he : S=T := packet_clm_ext S T ha (line_weyl_packet ha y p t)
  exact congrArg (fun L : LineH →L[ℂ] LineH => L f) he

end Strichartz.Free.RadialCovariance
