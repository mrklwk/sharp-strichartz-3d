module

public import Strichartz.BasisSlope
import all Strichartz.BasisSlope
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import all Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import all Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import all Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All Taylor coefficients of the Gaussian generating function.
The polynomial is the probabilists' Hermite polynomial. -/
noncomputable section
open Polynomial
namespace Strichartz.Free.Gauss.Line.Fock.Basis

theorem wave_derivative (u t : ℂ) :
    HasDerivAt (wave u) ((u-t)*wave u t) t := by
  have h := (((hasDerivAt_id t).const_mul u).sub
    (((hasDerivAt_id t).pow 2).div_const 2)).cexp
  change HasDerivAt (fun z : ℂ => Complex.exp (u*z-z^2/2)) _ t
  convert h using 1 <;> dsimp [wave] <;> ring

theorem hermite_wave_derivative (u t : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => aeval (u-z) (hermite n)*wave u z)
      (aeval (u-t) (hermite (n+1))*wave u t) t := by
  have hp := (hermite n).hasDerivAt_aeval (u-t) |>.comp t
    ((hasDerivAt_const t u).sub (hasDerivAt_id t))
  have h := hp.mul (wave_derivative u t)
  convert h using 1 <;>
    simp only [hermite_succ,map_sub,map_mul,aeval_X,Function.comp_def,
      Pi.mul_def,Pi.sub_def,id_eq,mul_one] <;> ring

theorem iterated_wave (u t : ℂ) (n : ℕ) :
    iteratedDeriv n (wave u) t = aeval (u-t) (hermite n)*wave u t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (wave u) = fun z => aeval (u-z) (hermite n)*wave u z := funext ih
    rw [he]
    exact (hermite_wave_derivative u t n).deriv

def waveSeries (u : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => aeval u (hermite n)/(n.factorial:ℂ))

theorem wave_analytic (u : ℂ) : HasFPowerSeriesAt (wave u) (waveSeries u) 0 := by
  have h : AnalyticAt ℂ (wave u) 0 := by unfold wave; fun_prop
  simpa only [waveSeries,iterated_wave,sub_zero,wave,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero,Complex.exp_zero,mul_one] using h.hasFPowerSeriesAt

theorem wave_coefficient (u : ℂ) (n : ℕ) :
    (waveSeries u).coeff n = aeval u (hermite n)/(n.factorial:ℂ) := by
  simp [waveSeries]

end Strichartz.Free.Gauss.Line.Fock.Basis
