module

public import Strichartz.SixRadialFourier
import all Strichartz.SixRadialFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The radial part of the continuous Gaussian frame

In dimension 2(k−1) of the relative coordinate, write n = k−3.
The measure is da db on a > 0, with the frame density 1/(4πa²)
included in the integrand. No regularity of the L² input is required.
-/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Six.Radial

abbrev parameters : Measure (ℝ × ℝ) := halfLine.prod volume

theorem frame (n : ℕ) (A B : ℝ) (f : RadialH) :
    Integrable (field n A B f) parameters ∧
      (∫ p, field n A B f p ∂parameters) = factor n A B / ((n:ℝ)+1) * ‖f‖^2 := by
  have hm : Measurable (field n A B f) :=
    ((coefficient_measurable n A B f).norm.pow_const 2).div
      (measurable_const.mul (measurable_fst.pow_const 2))
  have hn (p : ℝ × ℝ) : 0 ≤ field n A B f p := by unfold field; positivity
  have hv := vertical n A B f
  have hq := quadrant n A B f
  have he : (fun a => ∫ b, field n A B f (a,b)) =ᵐ[halfLine]
      fun a => ∫ s, density n A B f (a,s) ∂halfLine := hv.mono fun _ h => h.2
  have hi : Integrable (field n A B f) parameters := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hv.mono fun _ h => h.1,?_⟩
    simp only [Real.norm_of_nonneg (hn _)]
    exact hq.1.integral_prod_left.congr he.symm
  refine ⟨hi,?_⟩
  rw [parameters,integral_prod _ hi,integral_congr_ae he,← integral_prod _ hq.1,hq.2]

theorem basic (n : ℕ) (f : RadialH) :
    Integrable (field n 1 0 f) parameters ∧
      (∫ p, field n 1 0 f p ∂parameters) = ‖f‖^2 / ((n:ℝ)+1) := by
  refine ⟨(frame n 1 0 f).1,(frame n 1 0 f).2.trans ?_⟩
  simp [factor,div_eq_mul_inv,mul_comm]

theorem tangent (n : ℕ) (f : RadialH) :
    Integrable (field n (n+2) (-1) f) parameters ∧
      (∫ p, field n (n+2) (-1) f p ∂parameters) =
        ((n:ℝ)+2) * (‖f‖^2 / ((n:ℝ)+1)) := by
  refine ⟨(frame n (n+2) (-1) f).1,(frame n (n+2) (-1) f).2.trans ?_⟩
  unfold factor
  ring

theorem combined (n : ℕ) (f : RadialH) :
    (∫ p, (field n 1 0 f p + field n (n+2) (-1) f p) / ((n:ℝ)+3) ∂parameters) =
      ‖f‖^2 / ((n:ℝ)+1) := by
  rw [integral_div,integral_add (basic n f).1 (tangent n f).1,(basic n f).2,(tangent n f).2]
  field_simp
  ring

end Strichartz.Free.Six.Radial
