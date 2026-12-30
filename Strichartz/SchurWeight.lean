module

public import Strichartz.MultiplierLarge
import all Strichartz.MultiplierLarge
public import Strichartz.GaussianMoments
import all Strichartz.GaussianMoments

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual Gaussian Schur integrand and its integrability.
The mass parameter X is separate from s so that the interpolation
endpoints, including their safety margin, use the same statement. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Schmidt.Replace
open GaussianMoments

def schurDenominator (s X v : ℝ) := evenMultiplier v+E*X-kappa*s^2*v

def schurWeight (s X ell v : ℝ) :=
  kappa*s^2*v+(correction v-kappa*s^2*v-ell)^2/schurDenominator s X v

theorem schur_weight_nonneg {s X ell δ v : ℝ} (hδ : 0 < δ)
    (hD : δ ≤ schurDenominator s X v) (hv : 0 ≤ v) :
    0 ≤ schurWeight s X ell v := by
  unfold schurWeight
  have hp : 0 < schurDenominator s X v := hδ.trans_le hD
  have hk := kappa_pos
  positivity

theorem schur_weight_upper {s X ell δ v : ℝ} (hδ : 0 < δ)
    (hD : δ ≤ schurDenominator s X v) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    schurWeight s X ell v ≤ kappa*s^2+(2+kappa*s^2+|ell|)^2/δ := by
  have hw : kappa*s^2*v ≤ kappa*s^2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hv' (mul_nonneg kappa_pos.le (sq_nonneg s))
  have hd : |correction v-kappa*s^2*v-ell| ≤ 2+kappa*s^2+|ell| := by
    have h1 := abs_sub (correction v-kappa*s^2*v) ell
    have h2 := abs_sub (correction v) (kappa*s^2*v)
    rw [abs_of_nonneg (by have := kappa_pos; positivity : 0 ≤ kappa*s^2*v)] at h2
    linarith only [h1,h2,correction_bound hv hv',hw]
  have hs : (correction v-kappa*s^2*v-ell)^2 ≤ (2+kappa*s^2+|ell|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hq := div_le_div₀ (sq_nonneg (2+kappa*s^2+|ell|)) hs hδ hD
  unfold schurWeight
  linarith only [hw,hq]

theorem schur_density_integrable {s X ell δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → δ ≤ schurDenominator s X v) :
    Integrable (fun x : ℝ => density x*schurWeight s X ell (coordinate x)) := by
  let K := kappa*s^2+(2+kappa*s^2+|ell|)^2/δ
  have hi : Integrable (fun x : ℝ => density x*K) := by
    have h : Integrable density := by simpa only [pow_zero,mul_one] using monomial_integrable 0
    exact h.mul_const K
  have hc : Continuous (fun x : ℝ => density x*schurWeight s X ell (coordinate x)) := by
    apply Continuous.mul
    · unfold density; fun_prop
    · unfold schurWeight
      apply Continuous.add
      · unfold coordinate; fun_prop
      · apply Continuous.div
        · unfold correction coordinate; fun_prop
        · unfold schurDenominator evenMultiplier coordinate; fun_prop
        · intro x
          exact (hδ.trans_le (hD _ (coordinate_pos x).le (coordinate_le_one x))).ne'
  apply hi.mono_nonneg hc.aestronglyMeasurable
  · filter_upwards with x
    exact mul_nonneg (density_pos x).le
      (schur_weight_nonneg hδ (hD _ (coordinate_pos x).le (coordinate_le_one x)) (coordinate_pos x).le)
  · filter_upwards with x
    exact mul_le_mul_of_nonneg_left
      (schur_weight_upper hδ (hD _ (coordinate_pos x).le (coordinate_le_one x))
        (coordinate_pos x).le (coordinate_le_one x)) (density_pos x).le

theorem schur_denominator_original {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/100000 ≤ schurDenominator s (s^3) v := by
  have hc : (s^3)^(2/3:ℝ) = s^2 := by
    rw [← Real.rpow_natCast_mul hs]
    norm_num
  simpa only [schurDenominator,hc] using
    denominator_positive (X:=s^3) (pow_nonneg hs 3) hv hv'

end Strichartz.Schmidt.Replace
