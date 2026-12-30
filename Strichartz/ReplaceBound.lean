module

public import Strichartz.ReplaceCore
import all Strichartz.ReplaceCore

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A chord in the mass ratio s, including the zero-error endpoint. -/
noncomputable section
namespace Strichartz.Schmidt.Replace
set_option maxHeartbeats 2400000
variable {s t e D x y z : ℝ}

theorem root_lower (ht : 0 < t) (hu : t ≤ 281/500)
    (hs : 0 ≤ s) (hl : s ≤ 44/1000) (hy : 0 < y) (he : y^3 = W t s) :
    root t*(1+328/1000*s) ≤ y := by
  let r := (w t)^((3:ℝ)⁻¹)
  have hw : 0 < w t := by unfold w; positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hw _
  have hr' : r^3 = w t := by
    simpa [r] using Real.rpow_inv_natCast_pow (n:=3) hw.le (by decide)
  have h₁ : root t ≤ r := Joint.cube (sq_nonneg t)
    (by linarith only [pow_le_pow_left₀ ht.le hu 2]) hr hr'
  have h₂ : (1+328/1000*s)^3 ≤ 1+s := by
    linarith only [mul_le_mul_of_nonneg_right hl hs,
      mul_le_mul_of_nonneg_right hl (sq_nonneg s),hs]
  refine (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+328/1000*s by positivity)).trans ?_
  apply le_of_not_gt
  intro hh
  have hh' := pow_lt_pow_left₀ hh hy.le (by decide : 3 ≠ 0)
  rw [he,mul_pow,hr'] at hh'
  exact hh'.not_ge (mul_le_mul_of_nonneg_left h₂ hw.le)

theorem necessary (h : Error t s D x z) (ht : 0 < t) (hu : t ≤ 281/500)
    (hs : 0 ≤ s) (hl : s ≤ 44/1000) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (he : 0 ≤ e) (hy : 0 < y) (hey : y^3 = W t s)
    (hm : 999999/1000000*y*C < z+947/1000*β*(W t s)^2) :
    0 < line t s e D x := by
  have hz := error_bound h ht hs hd he
  have h₁ : (1+s)^2 ≤ 1+2044/1000*s := by
    linarith only [mul_le_mul_of_nonneg_right hl hs]
  have h₂ : (q t s)^2 ≤ bound t s := by
    unfold q W bound slope
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (a*w t))]
  have h₃ : 0 ≤ A*(1-D)+B := by
    have := sub_nonneg.mpr hd'
    unfold A B
    positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ β*(w t)^2 by unfold β; positivity)
  have h₅ := mul_le_mul_of_nonneg_right (root_lower ht hu hs hl hy hey)
    (show 0 ≤ C by norm_num [C])
  unfold line
  unfold upper at hz
  unfold W at hm
  linarith only [hz,h₄,h₅,mul_le_mul_of_nonneg_right h₂ h₃,hm]

def charge (t s e : ℝ) := bound t s*A+E*s-cost t e*s
def mixed (t s e : ℝ) := E*t^2*(1+s)*(1-e)
def base (t s e : ℝ) := line t s e 0 0

theorem line_eq (t s e D x : ℝ) :
    line t s e D x = base t s e - charge t s e*D + mixed t s e*x := by
  unfold base line charge mixed
  ring

def At (t s e : ℝ) := Joint.Enough t (base t s e) (charge t s e) (mixed t s e) (29/200)

theorem chord {S : ℝ} (h₀ : At t 0 e) (h₁ : At t S e)
    (hs : 0 ≤ s) (hS : s ≤ S) (hS' : 0 < S)
    (hd : 29/200 ≤ D) (hx : x ≤ 1/2) (hp : 2*t^2*(1+t^2)*x ≤ D+3/2*t^4)
    (hc : 9*t^2*x ≤ 7*D) :
    line t s e D x ≤ 0 := by
  have hz : line t 0 e D x ≤ 0 := by rw [line_eq]; exact h₀ _ _ hd hx hp hc
  have hh : line t S e D x ≤ 0 := by rw [line_eq]; exact h₁ _ _ hd hx hp hc
  apply nonpos_of_mul_nonpos_right _ hS'
  have he : S*line t s e D x = (S-s)*line t 0 e D x + s*line t S e D x := by
    unfold line bound
    ring
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hS) hz)
    (mul_nonpos_of_nonneg_of_nonpos hs hh)

end Strichartz.Schmidt.Replace
