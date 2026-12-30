module

public import Strichartz.SharpGaussPointCoeffs
import all Strichartz.SharpGaussPointCoeffs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Cubic reduction for the two Gaussian majorants

Set t = |1+z|^(1/3) and x = Re(1+z). For fixed t the admissible
variable y = t^3 - x is nonnegative. In each row, except on a small
interval of t, the cubic in y has negative discriminant and positive
constant term. On the omitted interval its coefficients are nonnegative.
-/
noncomputable section
namespace Strichartz.Free.Gauss
open Coeff
set_option maxHeartbeats 850000

private def negDisc (a b c d : ℝ) :=
  4*a*c^3+27*a^2*d^2+18*a*b*c*d-4*b^3*d-b^2*c^2

private theorem check_cubic {a b c d y : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (h : (b ≤ 0 ∧ 0 ≤ c) ∨ (0 < d ∧ 0 < negDisc a b c d)) :
    0 ≤ a*y^3-b*y^2+c*y+d := by
  rcases h with ⟨hb,hc⟩ | ⟨hd',hdisc⟩
  · rw [sub_eq_add_neg,← neg_mul]
    have hn := neg_nonneg.mpr hb
    positivity
  · exact (Cubic.pos ha hd' hy hdisc).le

private theorem first_disc (t : ℝ) :
    negDisc 6600 (19800*t^3-238500) (c1 t) (50*(t-1)^2*p1 t) = 75000000*delta1 (t^2) := by
  unfold negDisc c1 p1 delta1
  ring

private theorem second_disc (t : ℝ) :
    negDisc 4740 (14220*t^3-100870) (c2 t) (p2 t) = 100*delta2 (t^2) := by
  unfold negDisc c2 p2 delta2
  ring

theorem real_first {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ t^3) :
    0 ≤ 2700*t^10 + 31950*t^6*x + 164250*t^6 - 300000*t^4*x -
      6600*x^3 + 238500*x^2 - 190550*x + 59750 := by
  let y := t^3-x
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hp := p1_pos ht
  have he : 2700*t^10 + 31950*t^6*x + 164250*t^6 - 300000*t^4*x -
      6600*x^3 + 238500*x^2 - 190550*x + 59750 =
      6600*y^3-(19800*t^3-238500)*y^2+c1 t*y+50*(t-1)^2*p1 t := by
    unfold y c1 p1
    ring
  rw [he]
  refine check_cubic (by norm_num) (by positivity) hy ?_
  rcases lt_or_ge t (49/50) with hl|hl
  · right
    have hn : t-1 ≠ 0 := by linarith
    refine ⟨by positivity,?_⟩
    rw [first_disc]
    have hq := d1l_pos (sq_nonneg t)
      (by linarith only [pow_le_pow_left₀ ht hl.le 2])
    positivity
  rcases lt_or_ge t (251/250) with hr|hr
  · left
    exact ⟨by linarith only [pow_le_pow_left₀ ht hr.le 3],(c1_pos hl hr).le⟩
  · right
    have hn : t-1 ≠ 0 := by linarith
    refine ⟨by positivity,?_⟩
    rw [first_disc]
    have hq : 0 < delta1 (t^2) := d1r_pos
      (by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 251/250) hr 2])
    positivity

theorem real_second {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ t^3) :
    0 ≤ 703*t^10 + 11575*t^6*x + 41585*t^6 - 100000*t^4*x -
      4740*x^3 + 100870*x^2 - 58645*x + 13355 := by
  let y := t^3-x
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hp := p2_pos ht
  have he : 703*t^10 + 11575*t^6*x + 41585*t^6 - 100000*t^4*x -
      4740*x^3 + 100870*x^2 - 58645*x + 13355 =
      4740*y^3-(14220*t^3-100870)*y^2+c2 t*y+p2 t := by
    unfold y c2 p2
    ring
  rw [he]
  refine check_cubic (by norm_num) hp.le hy ?_
  rcases lt_or_ge t (89/50) with hl|hl
  · right
    refine ⟨hp,?_⟩
    rw [second_disc]
    have hq := d2l_pos (sq_nonneg t)
      (by linarith only [pow_le_pow_left₀ ht hl.le 2])
    positivity
  rcases lt_or_ge t (9/5) with hr|hr
  · left
    exact ⟨by linarith only [pow_le_pow_left₀ ht hr.le 3],(c2_pos hl hr).le⟩
  · right
    refine ⟨hp,?_⟩
    rw [second_disc]
    have hq : 0 < delta2 (t^2) := d2r_pos
      (by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5) hr 2])
    positivity

end Strichartz.Free.Gauss
