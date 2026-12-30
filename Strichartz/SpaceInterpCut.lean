module

public import Strichartz.SpaceCut
import all Strichartz.SpaceCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The analytic family of test functions for spatial interpolation

The deformation uses the real logarithm of the magnitude, including the
convention log 0 = 0. Thus the same formula handles every zero of a test.
-/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.SpaceInterp
variable {f : R3 → ℂ}

theorem cut_integrable (hf : SpaceCut f) : Integrable f := by
  obtain ⟨b,_,hb⟩ := hf.large
  exact (integrableOn_iff_integrable_of_support_subset (Set.Subset.refl _)).mp
    (Measure.integrableOn_of_bounded hf.finite.ne hf.meas.aestronglyMeasurable
      (ae_of_all _ hb))

def slope (f : R3 → ℂ) (x : R3) : ℝ := (5/7) * Real.log ‖f x‖

theorem slope_meas (hf : SpaceCut f) : Measurable (slope f) :=
  measurable_const.mul hf.meas.norm.log

theorem slope_bound (hf : SpaceCut f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |slope f x| ≤ C := by
  obtain ⟨a,ha,h₁⟩ := hf.small
  obtain ⟨b,_,h₂⟩ := hf.large
  refine ⟨(5/7) * (|Real.log a| + |Real.log b|),by positivity,?_⟩
  intro x
  rw [slope,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5/7)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases he : f x = 0
  · simpa only [he,norm_zero,Real.log_zero,abs_zero] using
      (add_nonneg (abs_nonneg (Real.log a)) (abs_nonneg (Real.log b)))
  have hlo := Real.log_le_log ha (h₁ x he)
  have hhi := Real.log_le_log (norm_pos_iff.mpr he) (h₂ x)
  apply abs_le.mpr
  constructor
  · linarith only [hlo,neg_le_abs (Real.log a),abs_nonneg (Real.log b)]
  · linarith only [hhi,le_abs_self (Real.log b),abs_nonneg (Real.log a)]

def deform (f : R3 → ℂ) (z : ℂ) (x : R3) : ℂ :=
  f x * Complex.exp ((z - ↑(2/5 : ℝ)) * (slope f x : ℂ))

theorem deform_center (f : R3 → ℂ) : deform f ↑(2/5 : ℝ) = f := by
  funext x
  simp [deform]

theorem deform_meas (hf : SpaceCut f) (z : ℂ) : Measurable (deform f z) :=
  hf.meas.mul (measurable_const.mul (slope_meas hf).complex_ofReal).cexp

theorem deform_norm (f : R3 → ℂ) {z : ℂ} {p : ℝ}
    (hp : 0 < p) (he : p = 1 + (z.re - 2/5) * (5/7)) (x : R3) :
    ‖deform f z x‖ = ‖f x‖ ^ p := by
  by_cases hx : f x = 0
  · simp [deform,hx,Real.zero_rpow hp.ne']
  have h := norm_pos_iff.mpr hx
  rw [deform,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.sub_re,Complex.ofReal_re,mul_zero,sub_zero,
    Real.rpow_def_of_pos h]
  nth_rw 1 [← Real.exp_log h]
  rw [← Real.exp_add]
  congr 1
  rw [slope,he]
  ring

theorem deform_cut (hf : SpaceCut f) {z : ℂ} {p : ℝ}
    (hp : 0 < p) (he : p = 1 + (z.re - 2/5) * (5/7)) : SpaceCut (deform f z) := by
  have hn (x : R3) (hx : deform f z x ≠ 0) : f x ≠ 0 := by
    intro h
    exact hx (by simp [deform,h])
  refine ⟨deform_meas hf z,?_,?_,lt_of_le_of_lt (measure_mono (show Function.support (deform f z) ⊆ Function.support f from fun x => hn x)) hf.finite⟩
  · obtain ⟨a,ha,h₁⟩ := hf.small
    refine ⟨a^p,by positivity,?_⟩
    intro x hx
    rw [deform_norm f hp he]
    exact Real.rpow_le_rpow ha.le (h₁ x (hn x hx)) hp.le
  · obtain ⟨b,hb,h₂⟩ := hf.large
    refine ⟨b^p,by positivity,?_⟩
    intro x
    rw [deform_norm f hp he]
    exact Real.rpow_le_rpow (norm_nonneg _) (h₂ x) hp.le

end Strichartz.Free.SpaceInterp
