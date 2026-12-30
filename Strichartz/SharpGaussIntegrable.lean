module

public import Strichartz.SharpGaussScale
import all Strichartz.SharpGaussScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Integrability of relative polynomial moments

On the set where the relative field has norm larger than one the
weighted cubic is bounded by the mass density of the difference.
On the complement we only need the reference mass. This also covers
the zero set of the reference field.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Gauss
open Lens Variational

theorem power_bound (z : ℂ) {k : ℕ} (hk : k ≤ 3) : ‖z‖^k ≤ 1 + ‖z‖^3 := by
  rcases le_total ‖z‖ 1 with h|h
  · exact (pow_le_one₀ (norm_nonneg z) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)

theorem weighted_bound (b z : ℂ) :
    density b * (1 + ‖z‖^3) ≤ 2 * density b + density (z*b) := by
  have hb : 0 ≤ density b := by unfold density; positivity
  rcases le_total ‖z‖ 1 with hz|hz
  · have hd : 0 ≤ density (z*b) := by unfold density; positivity
    linarith only [hd,mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg z) hz (n := 3)) hb]
  · have hp : ‖z‖^3 ≤ density z := by
      unfold density
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
    have he : density (z*b) = density z * density b := by
      unfold density
      rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [he]
    linarith only [hb,mul_le_mul_of_nonneg_left hp hb]

theorem weighted_integrable (f g : H) (c : ℝ) {φ : ℂ → ℝ} (hm : Measurable φ)
    (h : ∀ z : ℂ, |φ z| ≤ 1 + ‖z‖^3) :
    Integrable (fun p => density (U g p) * φ (rel f g c p)) := by
  have hi := ((finite g).const_mul (2:ℝ)).add (finite (c • f - g))
  refine hi.mono' ((finite g).1.mul (hm.comp (measurable_rel f g c)).aestronglyMeasurable) ?_
  have hu := linear_U c (-1) f g
  rw [neg_one_smul,← sub_eq_add_neg] at hu
  filter_upwards [hu] with p hp
  change ‖density (U g p) * φ (rel f g c p)‖ ≤
    2 * density (U g p) + density (U (c • f - g) p)
  by_cases hg : U g p = 0
  · have h0 : density (U g p) = 0 := by
      rw [hg,density,norm_zero,Real.zero_rpow (by norm_num)]
    rw [h0,zero_mul,norm_zero,mul_zero,zero_add]
    unfold density
    positivity
  have he : rel f g c p * U g p = U (c • f - g) p := by
    rw [hp,rel,sub_mul,div_mul_cancel₀ _ hg,one_mul]
    erw [Complex.real_smul,neg_one_smul ℝ (U g p),sub_eq_add_neg]
  have hd : 0 ≤ density (U g p) := by unfold density; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd,← he]
  exact (mul_le_mul_of_nonneg_left (h _) hd).trans (weighted_bound _ _)

theorem real_power (f g : H) (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    Integrable (fun p => density (U g p) * ((rel f g c p)^k).re) := by
  refine weighted_integrable f g c (φ := fun z => (z^k).re) (by fun_prop) fun z => ?_
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact power_bound z hk)

theorem abs_square (f g : H) (c : ℝ) :
    Integrable (fun p => density (U g p) * ‖rel f g c p‖^2) := by
  refine weighted_integrable f g c (φ := fun z => ‖z‖^2) (by fun_prop) fun z => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact power_bound z (by decide : 2 ≤ 3)

theorem cubic (f g : H) (c : ℝ) :
    Integrable (fun p => density (U g p) * (‖rel f g c p‖^2*(rel f g c p).re)) := by
  refine weighted_integrable f g c (φ := fun z => ‖z‖^2*z.re) (by fun_prop) fun z => ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (sq_nonneg _)).trans ?_
  rw [← pow_succ]
  exact le_add_of_nonneg_left zero_le_one

end Strichartz.Free.Gauss
