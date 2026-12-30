module

public import Strichartz.HermiteGaussianBounds
import all Strichartz.HermiteGaussianBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Gaussian diagonal is a rational recurrence times one square root.
This permits exact symbolic estimates at fixed small degrees. -/
noncomputable section
open Real
namespace Strichartz.Free.Gauss.Line.Fock.Basis

def gaussianFactor (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1/b
  | n+2 => ((2*(n:ℝ)+3)*gaussianFactor b (n+1) +
      (b-2)*((n:ℝ)+1)*gaussianFactor b n)/(b*((n:ℝ)+2))

theorem gaussian_diagonal_factor {b : ℝ} (hb : 0 < b) (n : ℕ) :
    gaussianDiagonal b n = gaussianFactor b n/√b := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [gaussianFactor] using gaussian_diagonal_zero hb
  | one =>
    rw [gaussian_diagonal_one hb,gaussianFactor]
    ring
  | more n h0 h1 =>
    have h := gaussian_diagonal_recurrence hb n
    rw [h0,h1] at h
    have hn : b*((n:ℝ)+2) ≠ 0 := by positivity
    rw [gaussianFactor]
    apply (mul_left_cancel₀ hn)
    rw [h]
    field_simp

theorem gaussian_diagonal_unit (n : ℕ) : gaussianDiagonal 1 n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [gaussian_diagonal_zero (by norm_num : (0:ℝ) < 1)]
  | one => norm_num [gaussian_diagonal_one (by norm_num : (0:ℝ) < 1)]
  | more n h0 h1 =>
    have h := gaussian_diagonal_recurrence (b:=1) (by norm_num) n
    rw [h0,h1] at h
    have hp : 0 < (n:ℝ)+2 := by positivity
    nlinarith only [h]

theorem inverse_sqrt_bounds {b l u : ℝ} (hb : 0 < b) (_hl : 0 ≤ l) (hu : 0 ≤ u)
    (hl2 : l^2*b ≤ 1) (hu2 : 1 ≤ u^2*b) : l ≤ 1/√b ∧ 1/√b ≤ u := by
  have hs : (√b)^2=b := sq_sqrt hb.le
  have hp : 0 < √b := sqrt_pos.mpr hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    have ht : (l*√b)^2 ≤ 1 := by rw [mul_pow,hs]; exact hl2
    nlinarith only [ht,sq_nonneg (l*√b-1)]
  · apply (div_le_iff₀ hp).mpr
    have ht : 1 ≤ (u*√b)^2 := by rw [mul_pow,hs]; exact hu2
    have hn : 0 ≤ u*√b := mul_nonneg hu hp.le
    nlinarith only [ht,hn]

end Strichartz.Free.Gauss.Line.Fock.Basis
