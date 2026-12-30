module

public import Strichartz.RadialCovariance30Packets
import all Strichartz.RadialCovariance30Packets

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact Möbius time and Gaussian exponent identities for a common chirp. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.RadialCovariance
open Gauss.Line.Fock Gauss.Line.Fock.Basis

def timeDenom (κ t : ℝ) : ℝ := 1+2*κ*t
def newTime (κ t : ℝ) : ℝ := t/timeDenom κ t

theorem chirped_denom (a : ℂ) (κ t : ℝ) (hd : timeDenom κ t≠0) :
    denom (a-Complex.I*κ) t=(timeDenom κ t:ℂ)*denom a (newTime κ t) := by
  have hd' : (timeDenom κ t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  unfold denom newTime
  push_cast
  field_simp
  simp only [timeDenom]
  push_cast
  linear_combination -2*(t:ℂ)*(κ:ℂ)*Complex.I_sq

theorem chirped_exponent {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0)
    (b : ℂ) (x : ℝ) :
    Complex.I*(t:ℂ)*b^2/denom (a-Complex.I*κ) t -
      ((a-Complex.I*κ)/denom (a-Complex.I*κ) t)*(x:ℂ)^2/2 +
      (b/denom (a-Complex.I*κ) t)*(x:ℂ) =
    ↑(κ*x^2/(2*timeDenom κ t):ℝ)*Complex.I +
      Complex.I*(newTime κ t:ℂ)*b^2/denom a (newTime κ t) -
      (a/denom a (newTime κ t))*(↑((timeDenom κ t)⁻¹*x):ℂ)^2/2 +
      (b/denom a (newTime κ t))*(↑((timeDenom κ t)⁻¹*x):ℂ) := by
  have hd' : (timeDenom κ t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  have hn := denom_ne ha (newTime κ t)
  rw [chirped_denom a κ t hd]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  set D : ℂ := (timeDenom κ t:ℂ)
  set d : ℂ := denom a (newTime κ t)
  have heT : (newTime κ t:ℂ)=(t:ℂ)/D := by simp [newTime,D]
  have heD : D=1+2*(κ:ℂ)*(t:ℂ) := by simp [D,timeDenom]
  have hed : D*d=D+2*Complex.I*(t:ℂ)*a := by
    dsimp [d]
    rw [denom,heT]
    field_simp
  rw [heT]
  field_simp [hd',hn]
  linear_combination -(x:ℂ)^2 * Complex.I*(κ:ℂ)*hed - (x:ℂ)^2*a*heD -
    2*(t:ℂ)*a*(κ:ℂ)*(x:ℂ)^2*Complex.I_sq

theorem packet_amp_ne {a : ℂ} (ha : 0<a.re) : amp a≠0 := by
  have hn : a≠0 := by intro h; simp [h] at ha
  exact Complex.cpow_ne_zero_iff.mpr (.inl (div_ne_zero
    (Complex.ofReal_ne_zero.mpr pi_pos.ne') (by simp [hn])))

def chirpAmplitude (a : ℂ) (κ t : ℝ) : ℂ :=
  (amp (a-Complex.I*κ)/amp ((a-Complex.I*κ)/denom (a-Complex.I*κ) t)) /
    ((Real.sqrt |(timeDenom κ t)⁻¹|:ℂ)*(amp a/amp (a/denom a (newTime κ t))))

theorem chirpAmplitude_mul {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0) :
    chirpAmplitude a κ t*(Real.sqrt |(timeDenom κ t)⁻¹|:ℂ)*
      (amp a/amp (a/denom a (newTime κ t))) =
        amp (a-Complex.I*κ)/amp ((a-Complex.I*κ)/denom (a-Complex.I*κ) t) := by
  rw [chirpAmplitude,mul_assoc]
  apply div_mul_cancel₀
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (inv_ne_zero hd))))
  · exact div_ne_zero (packet_amp_ne ha) (packet_amp_ne (Gauss.Line.Fock.Basis.width_pos ha _))

end Strichartz.Free.RadialCovariance
