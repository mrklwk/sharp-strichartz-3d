module

public import Strichartz.MultiplierPolynomial
import all Strichartz.MultiplierPolynomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The even multiplier for every X ≥ 216, with a pointwise proof.
Only the compact interval 0 ≤ X ≤ 216 needs the integral certificate. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace

theorem kappa_le : kappa ≤ 3/2 := by
  by_contra! h
  have hp := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3/2) (by decide : (6:ℕ) ≠ 0)
  rw [show (6:ℕ) = 3*2 by decide] at hp
  simp only [pow_mul] at hp
  rw [kappa_cube] at hp
  simp only [div_pow] at hp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/3)] at hp
  norm_num at hp

theorem large_scale {s : ℝ} (hs : 6 ≤ s) : 2*kappa*s^2+2 ≤ E*s^3 := by
  have h : 3*s^2+2 ≤ E*s^3 := by
    have h₀ : 0 ≤ s-6 := sub_nonneg.mpr hs
    unfold E
    linarith only [pow_nonneg h₀ 3,sq_nonneg (s-6),h₀]
  linarith only [h,mul_le_mul_of_nonneg_right kappa_le (sq_nonneg s)]

def denominator (s v : ℝ) := evenMultiplier v+E*s^3-kappa*s^2*v

theorem large_denominator {s v : ℝ} (hs : 6 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    kappa*s^2+2 ≤ denominator s v := by
  have hw := mul_le_mul_of_nonneg_left hv' (mul_nonneg kappa_pos.le (sq_nonneg s))
  have hm := even_positive hv hv'
  unfold denominator
  linarith only [hw,hm,large_scale hs]

theorem large_schur {s v : ℝ} (hs : 6 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    kappa*s^2*v+(correction v-kappa*s^2*v)^2/denominator s v ≤ A*s^3+B := by
  let T := kappa*s^2+2
  have hT : 0 < T := by dsimp [T]; have := kappa_pos; positivity
  have ha := large_denominator hs hv hv'
  have ha' : 0 < denominator s v := hT.trans_le ha
  have hw : kappa*s^2*v ≤ kappa*s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv' (mul_nonneg kappa_pos.le (sq_nonneg s))]
  have hd : |correction v-kappa*s^2*v| ≤ T := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by have := kappa_pos; positivity : 0 ≤ kappa*s^2*v)]
    dsimp [T]
    linarith only [correction_bound hv hv',hw]
  have hsq : (correction v-kappa*s^2*v)^2 ≤ T^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hr : (correction v-kappa*s^2*v)^2/denominator s v ≤ T := by
    apply (div_le_iff₀ ha').mpr
    nlinarith only [hsq,mul_le_mul_of_nonneg_left ha hT.le]
  have hE : E*s^3 ≤ A*s^3+B := by
    unfold E A B
    have hs₀ : 0 ≤ s := by linarith
    nlinarith only [pow_nonneg hs₀ 3]
  dsimp [T] at hr
  linarith only [hr,hw,large_scale hs,hE]

/-- The full even-sector quadratic inequality above the cutoff. -/
theorem even_large {s v : ℝ} (hs : 6 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1) (u b : ℂ) :
    kappa*s^2*v*‖u+b‖^2 ≤ (A*s^3+B)*‖u‖^2+
      (E*s^3+evenMultiplier v)*‖b‖^2+2*correction v*⟪u,b⟫_ℝ := by
  have ht : 0 < kappa*s^2+2 := by have := kappa_pos; positivity
  have ha := ht.trans_le (large_denominator hs hv hv')
  have h := multiplier_square (w:=kappa*s^2*v) (d:=correction v-kappa*s^2*v) ha u b
  have hb := mul_le_mul_of_nonneg_right (large_schur hs hv hv') (sq_nonneg ‖u‖)
  unfold denominator at h hb
  linarith only [h,hb]

/-- The same estimate in the original variable X. -/
theorem even_large_X {X v : ℝ} (hX : 216 ≤ X) (hv : 0 ≤ v) (hv' : v ≤ 1) (u b : ℂ) :
    kappa*X^(2/3:ℝ)*v*‖u+b‖^2 ≤ (A*X+B)*‖u‖^2+
      (E*X+evenMultiplier v)*‖b‖^2+2*correction v*⟪u,b⟫_ℝ := by
  have hX₀ : 0 ≤ X := by linarith
  have hr : 0 ≤ X^(1/3:ℝ) := Real.rpow_nonneg hX₀ _
  have he : (X^(1/3:ℝ))^3 = X := by
    simpa using Real.rpow_inv_natCast_pow (n:=3) hX₀ (by decide)
  have hs : 6 ≤ X^(1/3:ℝ) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr (by decide : (3:ℕ) ≠ 0)
    nlinarith only [he,hh,hX]
  have hh := even_large hs hv hv' u b
  rw [he,← Real.rpow_mul_natCast hX₀] at hh
  norm_num at hh
  simpa [Complex.inner,Complex.mul_re] using hh

end Strichartz.Schmidt.Replace
