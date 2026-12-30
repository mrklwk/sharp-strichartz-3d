module

public import Strichartz.LensPeriod
import all Strichartz.LensPeriod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Evaluation at the normalized three-dimensional Gaussian

The product model of space has the maximum norm. We therefore write
the Euclidean square explicitly as a sum of three squares.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Lens

def ground (x : Space) : ℂ := ↑(π ^ (-3/4:ℝ) * exp (-radiusSq x/2))

theorem ground_norm (x : Space) : ‖ground x‖ = π ^ (-3/4:ℝ) * exp (-radiusSq x/2) := by
  rw [ground,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem gaussian_integral (b : ℝ) :
    (∫ x : Space, exp (-b * radiusSq x)) = (√(π / b))^3 := by
  let f := fun t : ℝ => exp (-b * t^2)
  have hd (x : Space) : exp (-b * radiusSq x) = (f x.1.1*f x.1.2)*f x.2 := by
    unfold f radiusSq
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp only [hd]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x : Plane => f x.1*f x.2) f,
    Measure.volume_eq_prod,integral_prod_mul f f,show (∫ t, f t) = √(π/b) from integral_gaussian b]
  ring

theorem ground_power {p : ℝ} (hp : 0 < p) :
    (∫ x, ‖ground x‖ ^ p) = π ^ (-3/4*p + 3/2) * (2/p) ^ (3/2:ℝ) := by
  have hd (x : Space) : ‖ground x‖^p = π^(-3/4*p) * exp (-(p/2)*radiusSq x) := by
    rw [ground_norm,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul pi_pos.le,
      ← Real.exp_mul]
    congr 2
    ring
  simp only [hd]
  rw [integral_const_mul,gaussian_integral,
    show π/(p/2) = π*(2/p) by ring,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ π*(2/p))]
  norm_num
  rw [Real.mul_rpow pi_pos.le (by positivity),← mul_assoc,← Real.rpow_add pi_pos]

theorem ground_unit : (∫ x, ‖ground x‖ ^ 2) = 1 := by
  have he := ground_power (p := 2) (by norm_num)
  norm_num [Real.rpow_two] at he
  exact he

theorem ground_density : (∫ x, density (ground x)) = Strichartz.Space.gaussDen := by
  have he := ground_power (p := 10/3) (by norm_num)
  norm_num at he
  simpa only [density,Strichartz.Space.gaussDen,Real.rpow_neg_one] using he

theorem ground_mass : mass normalized (fun z => ground z.2) = 1 := by
  have hd : (∫ z : ℝ × Space, density (ground z.2) ∂angle.prod volume)
      = Strichartz.Space.gaussDen := by
    simpa only [one_mul,integral_const,probReal_univ,one_smul,ground_density] using
      (integral_prod_mul (μ := angle) (ν := (volume : Measure Space)) (fun _ => (1:ℝ))
        (fun x => density (ground x)))
  change (∫ z : ℝ × Space, density (ground z.2) ∂normalized) = 1
  rw [normalized,Strichartz.Space.spacetime,← Measure.volume_eq_prod,integral_smul_measure,
    hd,ENNReal.toReal_ofReal (inv_pos.mpr den_pos).le,smul_eq_mul,inv_mul_cancel₀ den_pos.ne']

def GroundState (v : ℝ × Space → ℂ) :=
  ∀ᵐ z ∂normalized, ‖v z‖ = ‖ground z.2‖

theorem GroundState.mass_eq {v : ℝ × Space → ℂ} (hv : GroundState v) : mass normalized v = 1 := by
  refine Eq.trans ?_ ground_mass
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [hz]

end Strichartz.Lens
