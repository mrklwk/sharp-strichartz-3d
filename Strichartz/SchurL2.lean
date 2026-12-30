module

public import Strichartz.SchurGround
import all Strichartz.SchurGround
public import Strichartz.MultiplierTimeCancellation
import all Strichartz.MultiplierTimeCancellation
public import Strichartz.EvenMultiplierDiagonalFormula
import all Strichartz.EvenMultiplierDiagonalFormula

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A scalar Gaussian Schur estimate implies the full quadratic
inequality for actual L² functions orthogonal to the ground Gaussian. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments

theorem schur_l2 {s X ell δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → δ ≤ schurDenominator s X v)
    (hS : average (fun x => schurWeight s X ell (coordinate x)) ≤ A*X+B)
    (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    kappa*s^2*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2) ≤
      (A*X+B)*‖z‖^2+E*X*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ) := by
  let u : LineH := z • standard 0
  have hn : Integrable (fun x : ℝ => ‖b x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)
  have hM : Integrable (fun x : ℝ => evenMultiplier (coordinate x)*‖b x‖^2) := by
    simpa only [even_polynomial_eval] using polynomial_act_integrable evenPolynomial b
  have hC : Integrable (fun x : ℝ => correction (coordinate x)*⟪u x,b x⟫_ℝ) := by
    simpa only [correction_polynomial_eval] using polynomial_pair_integrable correctionPolynomial u b
  have hI := L2.integrable_inner (𝕜:=ℝ) u b
  have hL : Integrable (fun x : ℝ => kappa*s^2*coordinate x*‖(u+b) x‖^2) := by
    convert (polynomial_act_integrable Polynomial.X (u+b)).const_mul (kappa*s^2) using 1
    ext x
    simp only [eval_X]
    ring
  have hG := schur_ground_integrable (ell:=ell) hδ hD z
  have hB : Integrable (fun x : ℝ => (E*X+evenMultiplier (coordinate x))*‖b x‖^2) := by
    simpa only [add_mul,Pi.add_def] using (hn.const_mul (E*X)).add hM
  have hCross : Integrable (fun x : ℝ => 2*(correction (coordinate x)-ell)*⟪u x,b x⟫_ℝ) := by
    convert (hC.sub (hI.const_mul ell)).const_mul 2 using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have h := integral_mono_ae hL ((hG.add hB).add hCross) (by
    filter_upwards [Lp.coeFn_add u b] with x hx
    have hp : 0 < schurDenominator s X (coordinate x) :=
      hδ.trans_le (hD _ (coordinate_pos x).le (coordinate_le_one x))
    have hh := multiplier_square (w:=kappa*s^2*coordinate x)
      (d:=correction (coordinate x)-kappa*s^2*coordinate x-ell) hp (u x) (b x)
    rw [hx,Pi.add_apply]
    simp only [Pi.add_apply]
    dsimp only [u] at hh ⊢
    convert hh using 1 <;> unfold schurWeight schurDenominator <;> ring)
  have hCrossEq :
      (∫ x : ℝ, 2*(correction (coordinate x)-ell)*⟪u x,b x⟫_ℝ) =
        2*(∫ x : ℝ, correction (coordinate x)*⟪u x,b x⟫_ℝ) := by
    have he (x : ℝ) : 2*(correction (coordinate x)-ell)*⟪u x,b x⟫_ℝ =
        2*(correction (coordinate x)*⟪u x,b x⟫_ℝ-ell*⟪u x,b x⟫_ℝ) := by ring
    simp_rw [he]
    rw [integral_const_mul,integral_sub hC (hI.const_mul ell),integral_const_mul,
      ground_real_pair_zero z b hb,mul_zero,sub_zero]
  have hBEq :
      (∫ x : ℝ, (E*X+evenMultiplier (coordinate x))*‖b x‖^2) =
        E*X*‖b‖^2+(∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2) := by
    simp only [add_mul]
    rw [integral_add (hn.const_mul (E*X)) hM,integral_const_mul,line_norm_sq_integral]
  have hLEq : (∫ x : ℝ, kappa*s^2*coordinate x*‖(u+b) x‖^2) =
      kappa*s^2*(∫ x : ℝ, coordinate x*‖(u+b) x‖^2) := by
    simp only [mul_assoc,integral_const_mul]
  simp only [Pi.add_apply] at h
  have hsum := integral_add (hG.add hB) hCross
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add hG hB,
    schur_ground_integral,hBEq,hCrossEq,hLEq] at h
  have hs := mul_le_mul_of_nonneg_left hS (sq_nonneg ‖z‖)
  dsimp only [u] at h
  linarith only [h,hs]

end Strichartz.Schmidt.Replace
