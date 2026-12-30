module

public import Mathlib.Data.Real.Basic
import all Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
import all Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import all Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The leading planar self-overlap for a regularized maximum

The mixed estimate first bounds the ratio of the residual coefficients.
For leading mass at most 18/25 use the squared overlap inequality. For
larger leading mass use the linear inequality after clearing its denominator.
-/
namespace Strichartz.Free.Smooth

variable {ℓ y b X c : ℝ}

theorem schmidt_mass_ratio (hℓ : 0 < ℓ) (hy : y ≤ (1-ℓ)/ℓ)
    (hc : 69/100 ≤ c) (hm : 3*c ≤ 1+2*ℓ)
    (hmix : 0 < y → c*(1+y)^4 ≤ 2*(1+y^2)^2) :
    107/200 ≤ ℓ ∧ y < 83/200 := by
  have hl : 107/200 ≤ ℓ := by linarith
  refine ⟨hl,?_⟩
  by_contra! h
  have hu : y ≤ 1 := hy.trans (by rw [div_le_iff₀ hℓ]; linarith)
  have hr : 213/125 * (1+y^2) ≤ (1+y)^2 := by
    linarith only [h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  have ht := hmix (by linarith)
  linarith only [hs,ht,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1+y)^4),
    sq_nonneg y,sq_nonneg (y^2)]

private theorem overlap_small (hℓ : 0 < ℓ) (h : ℓ ≤ 18/25)
    (hy : 0 ≤ y) (hr : y < 83/200) (hc : 69/100 ≤ c)
    (hb : 3*c ≤ b^2*(1+2*ℓ)) (hs : b^2 ≤ X*(1+y^2)) : 13/18 < X := by
  by_contra! hx
  have hv := pow_le_pow_left₀ hy hr.le 2
  have hu : b^2 ≤ 13/18 * (1+(83/200:ℝ)^2) := by
    refine hs.trans ((mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hk := mul_le_mul hu (show 1+2*ℓ ≤ 1+2*(18/25:ℝ) by linarith)
    (by positivity) (by positivity)
  linarith only [hk,hb,hc]

private theorem overlap_large (h : 18/25 ≤ ℓ) (hu : ℓ ≤ 1)
    (hp : 0 < b) (hc : 69/100 ≤ c)
    (hb : 3*c ≤ b^2*(1+2*ℓ)) (hs : b ≤ X+(1-ℓ)/(2*ℓ)) : 13/18 < X := by
  by_contra! hx
  have hℓ : 0 < ℓ := by linarith
  have hi : b-13/18 ≤ (1-ℓ)/(2*ℓ) := by linarith
  rw [le_div_iff₀ (by positivity)] at hi
  have hm : 18*ℓ*b ≤ 9+4*ℓ := by linarith only [hi]
  have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
    (by positivity : 0 ≤ 1+2*ℓ)
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg (18*ℓ))
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg (18*ℓ))
  have he := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (show ℓ^2 ≤ 1 by nlinarith))
  linarith only [hk,hb',hc',he,h,sq_nonneg (ℓ-18/25)]

theorem schmidt_overlap (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hy : 0 ≤ y)
    (hr : y ≤ (1-ℓ)/ℓ) (hp : 0 < b)
    (hc : 69/100 ≤ c) (hm : 3*c ≤ 1+2*ℓ) (hb : 3*c ≤ b^2*(1+2*ℓ))
    (hl : b ≤ X+(1-ℓ)/(2*ℓ)) (hs : b^2 ≤ X*(1+y^2))
    (hmix : 0 < y → c*(1+y)^4 ≤ 2*(1+y^2)^2) :
    107/200 ≤ ℓ ∧ y < 83/200 ∧ 13/18 < X := by
  obtain ⟨hmass,hsmall⟩ := schmidt_mass_ratio hℓ hr hc hm hmix
  refine ⟨hmass,hsmall,?_⟩
  rcases le_total ℓ (18/25) with h|h
  · exact overlap_small hℓ h hy hsmall hc hb hs
  · exact overlap_large h hu hp hc hb hl

end Strichartz.Free.Smooth
