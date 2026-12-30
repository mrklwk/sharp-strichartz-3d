module

public import Strichartz.SmoothScalar
import all Strichartz.SmoothScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Quantitative planar concentration and the high-degree spectral bound -/
namespace Strichartz.Free.Smooth

variable {ℓ y b X c C₂ C₃ C₄ m : ℝ}

private theorem small_mass_gap (hℓ : 0 < ℓ) (h : ℓ ≤ 18/25)
    (hy : 0 ≤ y) (hr : y < 83/200) (hc : 139/200 ≤ c)
    (hb : 3*c ≤ b^2*(1+2*ℓ)) (hs : b^2 ≤ X*(1+y^2)) : 29/40 < X := by
  by_contra! hx
  have hv := pow_le_pow_left₀ hy hr.le 2
  have hu : b^2 ≤ 29/40 * (1+(83/200:ℝ)^2) := by
    refine hs.trans ((mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hk := mul_le_mul hu (show 1+2*ℓ ≤ 1+2*(18/25:ℝ) by linarith)
    (by positivity) (by positivity)
  linarith only [hk,hb,hc]

private theorem large_mass_gap (h : 18/25 ≤ ℓ) (hu : ℓ ≤ 1)
    (hp : 0 < b) (hc : 139/200 ≤ c)
    (hb : 3*c ≤ b^2*(1+2*ℓ)) (hs : b ≤ X+(1-ℓ)/(2*ℓ)) : 29/40 < X := by
  by_contra! hx
  have hℓ : 0 < ℓ := by linarith
  have hi : b-29/40 ≤ (1-ℓ)/(2*ℓ) := by linarith
  rw [le_div_iff₀ (by positivity)] at hi
  have hm : 40*ℓ*b ≤ 20+9*ℓ := by linarith only [hi]
  have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
    (by positivity : 0 ≤ 1+2*ℓ)
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg (40*ℓ))
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg (40*ℓ))
  have he := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (show ℓ^2 ≤ 1 by nlinarith))
  linarith only [hk,hb',hc',he,h,sq_nonneg (ℓ-18/25)]

theorem schmidt_overlap_gap (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hy : 0 ≤ y)
    (hr : y ≤ (1-ℓ)/ℓ) (hp : 0 < b)
    (hc : 139/200 ≤ c) (hm : 3*c ≤ 1+2*ℓ) (hb : 3*c ≤ b^2*(1+2*ℓ))
    (hl : b ≤ X+(1-ℓ)/(2*ℓ)) (hs : b^2 ≤ X*(1+y^2))
    (hmix : 0 < y → c*(1+y)^4 ≤ 2*(1+y^2)^2) :
    29/40 < X := by
  have hsmall := (schmidt_mass_ratio hℓ hr (by linarith : 69/100 ≤ c) hm hmix).2
  rcases le_total ℓ (18/25) with h|h
  · exact small_mass_gap hℓ h hy hsmall hc hb hs
  · exact large_mass_gap h hu hp hc hb hl

/-- A large second moment forces a positive fourth-to-third moment ratio. -/
theorem moment_ratio_gap (hx : 29/40 < C₂)
    (h₂ : C₂^2 ≤ C₃ + 5/8*(C₂-C₃))
    (h₃ : C₃^2 ≤ C₂*(C₄ + 7/27*(C₃-C₄))) :
    0 < C₃ ∧ 1/100 < C₄/C₃ := by
  have hp : 0 < C₂ := by linarith
  have ht : 4/15*C₂ < C₃ := by
    linarith only [h₂,mul_lt_mul_of_pos_right hx hp]
  have hpos : 0 < C₃ := by linarith
  refine ⟨hpos,(lt_div_iff₀ hpos).mpr ?_⟩
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₃,mul_lt_mul_of_pos_right ht hpos]

theorem overlap_to_mass (hx : 29/40 < C₂)
    (h₂ : C₂^2 ≤ C₃ + 5/8*(C₂-C₃))
    (h₃ : C₃^2 ≤ C₂*(C₄ + 7/27*(C₃-C₄)))
    (h₄ : C₄ ≤ 32/9*m*C₃) : 9/3200 < m := by
  obtain ⟨hp,hr⟩ := moment_ratio_gap hx h₂ h₃
  have hu : C₄/C₃ ≤ 32/9*m := (div_le_iff₀ hp).mpr h₄
  linarith only [hu,hr]

theorem schmidt_mass_gap (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hy : 0 ≤ y)
    (hr : y ≤ (1-ℓ)/ℓ) (hp : 0 < b)
    (hc : 139/200 ≤ c) (hm : 3*c ≤ 1+2*ℓ) (hb : 3*c ≤ b^2*(1+2*ℓ))
    (hl : b ≤ X+(1-ℓ)/(2*ℓ)) (hs : b^2 ≤ X*(1+y^2))
    (hmix : 0 < y → c*(1+y)^4 ≤ 2*(1+y^2)^2)
    (hX : C₂ = X) (h₂ : C₂^2 ≤ C₃ + 5/8*(C₂-C₃))
    (h₃ : C₃^2 ≤ C₂*(C₄ + 7/27*(C₃-C₄)))
    (h₄ : C₄ ≤ 32/9*m*C₃) : 9/3200 < m :=
  overlap_to_mass ((schmidt_overlap_gap hℓ hu hy hr hp hc hm hb hl hs hmix).trans_eq hX.symm)
    h₂ h₃ h₄

theorem spectral_tail_lower (N u : ℝ) :
    3/4 + 9*N/16 ≤ (1 + 3*N/16 - 4*u/3)^2 + 4*u := by
  linarith only [sq_nonneg (3*N/16 - 4*u/3 - 1/2)]

theorem spectral_tail_gap {N : ℝ} (hN : 11 ≤ N) (u : ℝ) :
    (8/5:ℝ)^4 < (1 + 3*N/16 - 4*u/3)^2 + 4*u :=
  lt_of_lt_of_le (by linarith only [hN]) (spectral_tail_lower N u)

end Strichartz.Free.Smooth
