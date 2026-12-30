module

public import Strichartz.EvenMultiplierCompact
import all Strichartz.EvenMultiplierCompact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The even multiplier inequality for every parameter and every actual
L² function orthogonal to the ground Gaussian. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments

theorem large_schur_average {s : ℝ} (hs : 6 ≤ s) :
    average (fun x => schurWeight s (s^3) 0 (coordinate x)) ≤ A*s^3+B := by
  have hs₀ : 0 ≤ s := by linarith
  have hi := schur_density_integrable (ell:=0) (by norm_num : (0:ℝ)<1/100000)
    (fun v hv hv' => schur_denominator_original hs₀ hv hv')
  have hi₀ : Integrable density := by simpa only [pow_zero,mul_one] using monomial_integrable 0
  have h := integral_mono hi (hi₀.mul_const (A*s^3+B)) (fun x =>
    mul_le_mul_of_nonneg_left (show schurWeight s (s^3) 0 (coordinate x) ≤ A*s^3+B by
      simpa only [schurWeight,schurDenominator,denominator,sub_zero] using
        large_schur hs (coordinate_pos x).le (coordinate_le_one x)) (density_pos x).le)
  have hd : (∫ x, density x) = 1 := by
    simpa only [GaussianMoments.average,mul_one] using average_one
  rwa [integral_mul_const,hd,one_mul] at h

theorem even_l2_all {s : ℝ} (hs : 0 ≤ s)
    (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    kappa*s^2*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2) ≤
      (A*s^3+B)*‖z‖^2+E*s^3*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ) := by
  rcases le_total s 6 with h|h
  · exact even_l2_compact hs h z b hb
  · exact schur_l2 (by norm_num : (0:ℝ)<1/100000)
      (fun v hv hv' => schur_denominator_original hs hv hv') (large_schur_average h) z b hb

theorem even_l2_all_X {X : ℝ} (hX : 0 ≤ X)
    (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    kappa*X^(2/3:ℝ)*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2) ≤
      (A*X+B)*‖z‖^2+E*X*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ) := by
  have hr := even_l2_all (Real.rpow_nonneg hX (1/3:ℝ)) z b hb
  have he : (X^(1/3:ℝ))^3 = X := by
    simpa using Real.rpow_inv_natCast_pow (n:=3) hX (by decide)
  rw [he,← Real.rpow_mul_natCast hX] at hr
  norm_num only at hr
  exact hr

end Strichartz.Schmidt.Replace
