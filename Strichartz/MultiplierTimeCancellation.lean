module

public import Strichartz.HermiteTimeEstimates
import all Strichartz.HermiteTimeEstimates
public import Strichartz.MultiplierCorrection
import all Strichartz.MultiplierCorrection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual correction multiplier in the replacement argument has
zero time-averaged pairing between the Gaussian and every orthogonal
L² input. This is an unconditional cancellation identity, not the full
replacement inequality. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments

def correctionPolynomial : ℝ[X] :=
  C ((100000:ℝ)⁻¹) * ((-640152)*X*(1-X)^8 +
    3148704*X^2*(1-X)^7 -12622764*X^3*(1-X)^6 +
    17744454*X^4*(1-X)^5 -9666594*X^5*(1-X)^4 +
    6206088*X^6*(1-X)^3 +1139904*X^7*(1-X)^2 +
    568620*X^8*(1-X) +75050*X^9)

theorem correction_polynomial_eval (v : ℝ) :
    correctionPolynomial.eval v = correction v := by
  simp [correctionPolynomial,correction]
  ring

theorem correction_time_cancellation {a : ℂ} (ha : 0 < a.re) (c : ℂ) (f : LineH)
    (hf : ⟪Free.Gauss.Line.Fock.unitPacket ha c,f⟫_ℂ = 0) :
    (∫ t : ℝ, (Free.Gauss.OscTime.μ a t:ℂ) *
      (∫ x : ℝ, (↑(correction (coordinate (nu a t*(x-center a c t)))):ℂ) *
        conj (lineFlow t (Free.Gauss.Line.Fock.unitPacket ha c) x)*lineFlow t f x)) = 0 := by
  have h := time_average_ground_cross ha c correctionPolynomial f
    (by simpa only [shifted_zero] using hf)
  simpa only [evolved_form_integral,movingWeight,correction_polynomial_eval,shifted_zero] using h

end Strichartz.Schmidt.Replace
