module

public import Strichartz.EvenMultiplierL2
import all Strichartz.EvenMultiplierL2
public import Strichartz.HermiteTransportForm
import all Strichartz.HermiteTransportForm
public import Strichartz.HermiteRealPair
import all Strichartz.HermiteRealPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact multiplier at every time, for any admissible complex
Gaussian width and center. All forms use the actual free evolution. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

theorem even_moving_form {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)
    {X : ℝ} (hX : 0 ≤ X) (z : ℂ) (b : LineH) (hb : ⟪unitPacket ha c,b⟫_ℂ = 0) :
    kappa*X^(2/3:ℝ)*(evolvedForm Polynomial.X a c t
      (z • unitPacket ha c+b) (z • unitPacket ha c+b)).re ≤
      (A*X+B)*‖z‖^2+E*X*‖b‖^2+(evolvedForm evenPolynomial a c t b b).re+
      2*(evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b).re := by
  have hb' : ⟪standard 0,hermiteTransport ha c t b⟫_ℂ = 0 := by
    rw [← hermite_transport_ground ha c t,(hermiteTransport ha c t).inner_map_map,hb]
  have h := even_l2_all_X hX z (hermiteTransport ha c t b) hb'
  rw [(hermiteTransport ha c t).norm_map] at h
  have hz : hermiteTransport ha c t (z • unitPacket ha c)=z • standard 0 := by
    rw [map_smul,hermite_transport_ground]
  have hzb : hermiteTransport ha c t (z • unitPacket ha c+b)=
      z • standard 0+hermiteTransport ha c t b := by rw [map_add,hz]
  simp only [transport_form ha c t,hzb,hz,polynomial_act_quadratic,Complex.ofReal_re]
  rw [← polynomial_real_pair_complex]
  simpa only [eval_X,even_polynomial_eval,correction_polynomial_eval] using h

theorem even_moving_integral {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)
    {X : ℝ} (hX : 0 ≤ X) (z : ℂ) (b : LineH) (hb : ⟪unitPacket ha c,b⟫_ℂ = 0) :
    kappa*X^(2/3:ℝ)*(∫ x : ℝ, coordinate (nu a t*(x-center a c t))*
      ‖lineFlow t (z • unitPacket ha c+b) x‖^2) ≤
      (A*X+B)*‖z‖^2+E*X*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate (nu a t*(x-center a c t)))*‖lineFlow t b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate (nu a t*(x-center a c t)))*
        ⟪lineFlow t (z • unitPacket ha c) x,lineFlow t b x⟫_ℝ) := by
  have h := even_moving_form ha c t hX z b hb
  rw [evolved_form_quadratic,evolved_form_quadratic,evolved_form_real_integral] at h
  simpa only [Complex.ofReal_re,movingWeight,eval_X,even_polynomial_eval,
    correction_polynomial_eval] using h

end Strichartz.Schmidt.Replace
