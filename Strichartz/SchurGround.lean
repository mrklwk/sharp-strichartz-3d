module

public import Strichartz.SchurWeight
import all Strichartz.SchurWeight
public import Strichartz.HermitePolynomialPair
import all Strichartz.HermitePolynomialPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Schur integrand against the actual normalized ground Gaussian. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments

theorem ground_smul_density (z : ℂ) :
    ∀ᵐ x : ℝ, ‖(z • standard 0) x‖^2 = ‖z‖^2*density x := by
  filter_upwards [Lp.coeFn_smul z (standard 0),standard_ground_density] with x hx hg
  rw [hx,Pi.smul_apply,norm_smul,mul_pow,hg]

theorem schur_ground_integrable {s X ell δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → δ ≤ schurDenominator s X v) (z : ℂ) :
    Integrable (fun x : ℝ => schurWeight s X ell (coordinate x)*‖(z • standard 0) x‖^2) := by
  apply ((schur_density_integrable (ell:=ell) hδ hD).const_mul (‖z‖^2)).congr
  filter_upwards [ground_smul_density z] with x hx
  rw [hx]
  ring

theorem schur_ground_integral (s X ell : ℝ) (z : ℂ) :
    (∫ x : ℝ, schurWeight s X ell (coordinate x)*‖(z • standard 0) x‖^2) =
      ‖z‖^2*average (fun x => schurWeight s X ell (coordinate x)) := by
  change _ = ‖z‖^2*(∫ x : ℝ, density x*schurWeight s X ell (coordinate x))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ground_smul_density z] with x hx
  rw [hx]
  ring

theorem ground_real_pair_zero (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    (∫ x : ℝ, ⟪(z • standard 0) x,b x⟫_ℝ) = 0 := by
  rw [line_real_pair_integral,inner_smul_left,hb,mul_zero]
  rfl

end Strichartz.Schmidt.Replace
