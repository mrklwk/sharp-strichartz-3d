module

public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A direct majorant for the mass around one Gaussian

For small residuals factor the difference of the quartic majorant and
the fractional power. For large residuals compare that difference at
the reverse triangle bound.
-/
noncomputable section
namespace Strichartz.Free.Gauss

private theorem cube_two_thirds {s : ℝ} (hs : 0 ≤ s) :
    (s^(2/3:ℝ))^3 = s^2 := by
  rw [← Real.rpow_mul_natCast hs, show (2/3:ℝ)*↑(3:ℕ) = 2 by norm_num, Real.rpow_two]

private theorem fifth_two_thirds {s : ℝ} (hs : 0 ≤ s) :
    (s^(2/3:ℝ))^5 = s^(10/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hs, show (2/3:ℝ)*↑(5:ℕ) = 10/3 by norm_num]

private theorem direct_base {s : ℝ} (hs : 0 ≤ s) :
    s^(10/3:ℝ) ≤ (s^2+2*s^4)/3 := by
  let x := s^(2/3:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h : x^5 ≤ (x^3 + 2*(x^3)^2)/3 := by
    have hh : 0 ≤ x^3*(x-1)^2*(2*x+1) := by positivity
    linarith only [hh]
  simpa only [x, cube_two_thirds hs, fifth_two_thirds hs, ← pow_mul] using h

private theorem direct_factor {s : ℝ} (hs : 0 ≤ s) :
    2/3*s^4 - s^(10/3:ℝ) = (s^(2/3:ℝ))^5 * (2/3*s^(2/3:ℝ) - 1) := by
  rw [show s^4 = (s^2)^2 by ring, ← cube_two_thirds hs, ← fifth_two_thirds hs]
  ring

private theorem direct_mono {s t : ℝ} (hs : 7 ≤ s) (hst : s ≤ t) :
    2/3*s^4 - s^(10/3:ℝ) ≤ 2/3*t^4 - t^(10/3:ℝ) := by
  have h0 : 0 ≤ s := by linarith
  have ht : 0 ≤ t := h0.trans hst
  have hu : 2 ≤ s^(2/3:ℝ) := by
    apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
    rw [cube_two_thirds h0]
    nlinarith only [hs]
  have hv := Real.rpow_le_rpow h0 hst (by norm_num : (0:ℝ) ≤ 2/3)
  rw [direct_factor h0, direct_factor (h0.trans hst)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hv 5)
    (by linarith only [hv]) (by linarith only [hu]) (by positivity)

private theorem direct_small {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 8) :
    2/3*r^4 ≤ 8/3*r^(10/3:ℝ) := by
  have hh : r^(2/3:ℝ) ≤ 4 := by
    apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
    rw [cube_two_thirds hr]
    nlinarith only [hr,hu]
  have he : r^(10/3:ℝ)*r^(2/3:ℝ) = r^4 := by
    rw [← Real.rpow_add_of_nonneg hr (by norm_num) (by norm_num),
      show (10/3:ℝ)+2/3 = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
  have hp := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r^(10/3:ℝ))
  rw [he] at hp
  linarith only [hp]

private theorem direct_large {r s : ℝ} (hr : 8 ≤ r) (hs : r-1 ≤ s) :
    s^(10/3:ℝ) ≤ (s^2+2*s^4)/3 - 2/3*r^4 + 8/3*r^(10/3:ℝ) := by
  have hr0 : 0 ≤ r := by linarith
  have hd := direct_mono (by linarith : 7 ≤ r-1) hs
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ r-1)
    (sub_le_self r zero_le_one) (by norm_num : (0:ℝ) ≤ 10/3)
  have he : r^4 - 4*r^3 ≤ (r-1)^4 := by linarith only [sq_nonneg (2*r-1), sq_nonneg r]
  have hc : 2*r^3 ≤ r^(10/3:ℝ) := by
    apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
    rw [← Real.rpow_mul_natCast hr0, show (10/3:ℝ)*↑(3:ℕ) = ↑(10:ℕ) by norm_num,
      Real.rpow_natCast]
    linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^9)]
  linarith only [hd, hpow, he, hc, sq_nonneg s, show 0 ≤ r^(10/3:ℝ) by positivity]

theorem direct_point (z : ℂ) :
    ‖1+z‖^(10/3:ℝ) ≤ 1 + 10/3*z.re + 4/3*(z^2).re + 3*‖z‖^2 +
      8/3*(‖z‖^2*z.re) + 8/3*‖z‖^(10/3:ℝ) := by
  have he : 1 + 10/3*z.re + 4/3*(z^2).re + 3*‖z‖^2 + 8/3*(‖z‖^2*z.re) =
      (‖1+z‖^2+2*‖1+z‖^4)/3 - 2/3*‖z‖^4 := by
    rw [show ‖1+z‖^4 = (‖1+z‖^2)^2 by ring, show ‖z‖^4 = (‖z‖^2)^2 by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, sq z, Complex.mul_re]
    ring
  rw [he]
  rcases le_total ‖z‖ 8 with hr | hr
  · linarith only [direct_base (norm_nonneg (1+z)), direct_small (norm_nonneg z) hr]
  · apply direct_large hr
    simpa only [norm_neg, norm_one, sub_neg_eq_add, add_comm] using norm_sub_norm_le z (-1)

end Strichartz.Free.Gauss
