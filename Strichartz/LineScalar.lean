module

public import Strichartz.HermiteCentral
import all Strichartz.HermiteCentral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The scalar minimization for the three-coordinate estimate on
the line. All coefficients and interval endpoints are rational. -/
noncomputable section
namespace Strichartz.Free.LineScalar

theorem seed {V m : ℝ} (hl : V < 13/125) (hs : 5/9*(1-5*V/2) ≤ m) : 2/5 ≤ m := by
  linarith only [hl,hs]

theorem seed_ratio {C₅ C₆ V m : ℝ} (hl : V < 13/125)
    (hs : 5/9*(C₆/C₅) ≤ m)
    (hr : 1 - V / ((1-11/27)*(1-14/64)*(1-17/125)) ≤ C₆/C₅) :
    2/5 ≤ m := by
  apply seed hl
  norm_num at hr
  linarith only [hs,hr]

private theorem lower {m z V : ℝ} (hm : 2/5 ≤ m)
    (hv : 3*m^2*(2/5*(1-m)-z)+3*(33/2)*m*z^2 ≤ V) :
    6/5*m^2*(1-m)-m^3/22 ≤ V := by
  linarith only [hv,mul_nonneg (show (0:ℝ) ≤ m by linarith only [hm]) (sq_nonneg (33*z-m))]

private theorem first {m : ℝ} (hm : 2/5 ≤ m) (hi : m ≤ 211/250) :
    13/125 ≤ 6/5*m^2*(1-m)-m^3/22 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hm) i)
    (pow_nonneg (sub_nonneg.mpr hi) j)
  linarith only [h 0 3,h 1 2,h 2 1,h 3 0]

private theorem second {m : ℝ} (hm : 211/250 ≤ m) (hi : m ≤ 43/50) :
    2*(1-m)/3 ≤ 6/5*m^2*(1-m)-m^3/22 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hm) i)
    (pow_nonneg (sub_nonneg.mpr hi) j)
  linarith only [h 0 3,h 1 2,h 2 1,h 3 0]

private theorem last {m z : ℝ} (hm : 43/50 ≤ m)
    (hz : z ≤ (2/5-2/9)*(1-m)) :
    2*(1-m)/3 ≤ 3*m^2*(2/5*(1-m)-z)+3*(33/2)*m*z^2 := by
  have ha : 0 ≤ m := by linarith only [hm]
  have hp : 0 ≤ (m-33*(2/5-2/9)*(1-m)) := by linarith only [hm]
  have hx : 0 ≤ 3*(33/2)*(2/5-2/9)^2*m-2*(1+m)/3 := by linarith only [hm]
  linarith only [mul_nonneg hx (sq_nonneg (1-m)),
    mul_nonneg ha (mul_nonneg hp (sub_nonneg.mpr hz)),
    mul_nonneg ha (sq_nonneg ((2/5-2/9)*(1-m)-z))]

theorem triple {u V z : ℝ} (hu : 0 ≤ u) (hm : 2/5 ≤ 1-u)
    (hz : z ≤ (2/5-2/9)*u) (hv : 3*(1-u)^2*(2/5*u-z)+3*(33/2)*(1-u)*z^2 ≤ V) :
    min (13/125) (2*u/3) ≤ V := by
  generalize he : 1-u=m at hm hv
  have h : u=1-m := by linarith only [he]
  rw [h] at hu hz hv ⊢
  rcases le_total m (211/250) with h₁|h₁
  · exact (min_le_left _ _).trans ((first hm h₁).trans (lower hm hv))
  refine (min_le_right _ _).trans ?_
  rcases le_total m (43/50) with h₂|h₂
  · exact (second h₁ h₂).trans (lower hm hv)
  exact (last h₂ hz).trans hv

theorem small {u V z : ℝ} (hu : 0 ≤ u) (hm : 2/5 ≤ 1-u)
    (hz : z ≤ (2/5-2/9)*u) (hv : 3*(1-u)^2*(2/5*u-z)+3*(33/2)*(1-u)*z^2 ≤ V)
    (hl : V < 13/125) : u < 39/250 ∧ 2*u/3 ≤ V := by
  have h := (min_le_iff.mp (triple hu hm hz hv)).resolve_left hl.not_ge
  exact ⟨by linarith only [h,hl],h⟩

end Strichartz.Free.LineScalar
