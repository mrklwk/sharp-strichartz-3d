module

public import Strichartz.Euler
import all Strichartz.Euler

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Integrability of the weighted square in the signed test -/

namespace Strichartz

open MeasureTheory

/-- The weighted square in the signed test is integrable as soon as both
power integrals are finite. -/
theorem mixed_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v w : Ω → ℂ}
    (hv : Integrable (fun x => ‖v x‖ ^ (10/3 : ℝ)) μ)
    (hw : Integrable (fun x => ‖w x‖ ^ (10/3 : ℝ)) μ) :
    Integrable (fun x => ‖v x‖ ^ (4/3 : ℝ) * ‖w x‖^2) μ := by
  have hm : AEStronglyMeasurable
      (fun x => ‖v x‖ ^ (4/3 : ℝ) * ‖w x‖^2) μ := by
    have hva (z : ℂ) : ‖z‖ ^ (4/3 : ℝ) = (‖z‖ ^ (10/3 : ℝ)) ^ (2/5 : ℝ) := by
      rw [← Real.rpow_mul (norm_nonneg z)]
      norm_num
    have hwa (z : ℂ) : ‖z‖^2 = (‖z‖ ^ (10/3 : ℝ)) ^ (3/5 : ℝ) := by
      rw [← Real.rpow_mul (norm_nonneg z), show (10/3 : ℝ) * (3/5) = 2 by norm_num,
        Real.rpow_two]
    simp only [hva, hwa]
    exact ((hv.aemeasurable.pow_const (2/5 : ℝ)).mul
      (hw.aemeasurable.pow_const (3/5 : ℝ))).aestronglyMeasurable
  refine ((hv.div_const (5/2)).add (hw.div_const (5/3))).mono_nonneg hm ?_ ?_
  · exact ae_of_all μ fun x =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg (v x)) _) (sq_nonneg _)
  · refine ae_of_all μ fun x => ?_
    have hpq : Real.HolderConjugate (5/2) (5/3) := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hy := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (norm_nonneg (v x)) (4/3 : ℝ)) (sq_nonneg ‖w x‖) hpq
    rw [← Real.rpow_mul (norm_nonneg (v x)), ← Real.rpow_natCast_mul (norm_nonneg (w x)),
      show (4/3 : ℝ) * (5/2) = 10/3 by norm_num,
      show (↑(2 : ℕ) : ℝ) * (5/3) = 10/3 by norm_num] at hy
    exact hy

/-- The second input in the mixed estimate is just a real multiple of
one of the directions already tested in the maximizing inequality. -/
theorem mixed_scaled_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a c : ℝ} {f v : Ω → ℂ}
    (hv : Integrable (fun x => ‖v x‖ ^ (10/3 : ℝ)) μ)
    (hint : ∀ r : ℝ, Integrable (fun x => ‖f x + r • (c • v x)‖ ^ (10/3 : ℝ)) μ) :
    Integrable (fun x => ‖v x‖ ^ (4/3 : ℝ) * ‖c • f x - (a*c^2) • v x‖^2) μ := by
  apply mixed_integrable (w := fun x => c • f x - (a*c^2) • v x) hv
  have he : (fun x => ‖c • f x - (a*c^2) • v x‖ ^ (10/3 : ℝ)) =
      fun x => ‖c‖ ^ (10/3 : ℝ) * ‖f x + (-a) • (c • v x)‖ ^ (10/3 : ℝ) := by
    funext x
    have id : c • f x - (a*c^2) • v x = c • (f x + (-a) • (c • v x)) := by
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
      ring
    rw [id, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [he]
  exact (hint (-a)).const_mul _

end Strichartz
