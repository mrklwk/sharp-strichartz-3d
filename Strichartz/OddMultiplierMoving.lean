module

public import Strichartz.EvenMultiplierMoving
import all Strichartz.EvenMultiplierMoving
public import Strichartz.OddMultiplierDiagonal
import all Strichartz.OddMultiplierDiagonal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments

theorem odd_l2_all_X {X : ℝ} (hX : 0 ≤ X) (b : LineH) :
    kappa*X^(2/3:ℝ)*(∫ x : ℝ, coordinate x*‖b x‖^2) ≤
      E*X*‖b‖^2+∫ x : ℝ, oddMultiplier (coordinate x)*‖b x‖^2 := by
  have hL : Integrable (fun x : ℝ => kappa*X^(2/3:ℝ)*(coordinate x*‖b x‖^2)) := by
    simpa only [eval_X] using (polynomial_act_integrable Polynomial.X b).const_mul (kappa*X^(2/3:ℝ))
  have hn : Integrable (fun x : ℝ => ‖b x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)
  have hO : Integrable (fun x : ℝ => oddMultiplier (coordinate x)*‖b x‖^2) := by
    simpa only [odd_polynomial_eval] using polynomial_act_integrable oddPolynomial b
  have h := integral_mono hL ((hn.const_mul (E*X)).add hO) (fun x => by
    have hp := mul_le_mul_of_nonneg_right (odd_majorant hX (coordinate_pos x).le) (sq_nonneg ‖b x‖)
    simpa only [Pi.add_apply,add_mul,mul_assoc] using hp)
  simp only [Pi.add_apply] at h
  rw [integral_add (hn.const_mul (E*X)) hO,integral_const_mul,integral_const_mul,
    line_norm_sq_integral] at h
  exact h

theorem odd_moving_form {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)
    {X : ℝ} (hX : 0 ≤ X) (b : LineH) :
    kappa*X^(2/3:ℝ)*(evolvedForm Polynomial.X a c t b b).re ≤
      E*X*‖b‖^2+(evolvedForm oddPolynomial a c t b b).re := by
  have h := odd_l2_all_X hX (hermiteTransport ha c t b)
  rw [(hermiteTransport ha c t).norm_map] at h
  simpa only [transport_form ha c t,polynomial_act_quadratic,Complex.ofReal_re,
    eval_X,odd_polynomial_eval] using h

end Strichartz.Schmidt.Replace
