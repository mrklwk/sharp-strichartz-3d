module

public import Strichartz.MultiplierCoefficient
import all Strichartz.MultiplierCoefficient
public import Mathlib.Analysis.InnerProductSpace.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Completing the square for the Gaussian multiplier. The odd part
has an explicit cubic majorant, with no optimization left to perform. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace

/-- This is the weighted Schur-complement inequality, before integration. -/
theorem multiplier_square {a w d : ℝ} (ha : 0 < a) (u v : ℂ) :
    w*‖u+v‖^2 ≤ (w+d^2/a)*‖u‖^2+(w+a)*‖v‖^2+2*(w+d)*⟪u,v⟫_ℝ := by
  have h := add_nonneg (sq_nonneg (a*v.re+d*u.re)) (sq_nonneg (a*v.im+d*u.im))
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im] at ⊢
  apply (mul_le_mul_iff_right₀ ha).mp
  have he : a*(d^2/a) = d^2 := mul_div_cancel₀ _ ha.ne'
  have he' := congrArg (fun z : ℝ => z*(u.re*u.re+u.im*u.im)) he
  nlinarith only [h,he']

/-- Exact maximization of a quadratic minus a positive cubic. -/
theorem cubic_multiplier {k e s : ℝ} (hk : 0 ≤ k) (he : 0 < e) (hs : 0 ≤ s) :
    k*s^2-e*s^3 ≤ 4*k^3/(27*e^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 27*e^2)).mpr
  have h : 0 ≤ (3*e*s-2*k)^2*(3*e*s+k) := by positivity
  nlinarith only [h]


theorem odd_majorant {X v : ℝ} (hX : 0 ≤ X) (hv : 0 ≤ v) :
    kappa*X^(2/3:ℝ)*v ≤ E*X+oddMultiplier v := by
  have hs : 0 ≤ X^(1/3:ℝ) := Real.rpow_nonneg hX _
  have h₂ : (X^(1/3:ℝ))^2 = X^(2/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hX]
    norm_num
  have h₃ : (X^(1/3:ℝ))^3 = X := by
    simpa using Real.rpow_inv_natCast_pow (n:=3) hX (by decide)
  have h := cubic_multiplier (mul_nonneg kappa_pos.le hv)
    (show 0 < E by norm_num [E]) hs
  rw [h₂,h₃,mul_pow] at h
  unfold oddMultiplier
  convert (sub_le_iff_le_add.mp h) using 1 <;> ring


/-- A common linear majorant controls every high Hermite degree. -/
theorem odd_linear {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    oddMultiplier v ≤ 28/25*v := by
  have hk : 4*kappa^3/(27*E^2) ≤ 28/25 := by
    rw [kappa_cube]
    apply (div_le_iff₀ (by norm_num [E] : 0 < 27*E^2)).mpr
    have hpower : (5/3:ℝ)^(9/2:ℝ) ≤ (28/25)*(27*E^2) := by
      apply (sq_le_sq₀ (by positivity) (by norm_num [E])).mp
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/3)]
      norm_num [E]
    nlinarith only [hpower]
  have ht : v^3 ≤ v := by
    have h := pow_le_one₀ hv hv' (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_right h hv]
  unfold oddMultiplier
  calc
    _ = (4*kappa^3/(27*E^2))*v^3 := by ring
    _ ≤ (28/25)*v^3 := mul_le_mul_of_nonneg_right hk (pow_nonneg hv 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)


end Strichartz.Schmidt.Replace
