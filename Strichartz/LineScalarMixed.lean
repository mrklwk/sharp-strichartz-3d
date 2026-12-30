module

public import Strichartz.LineScalar
import all Strichartz.LineScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar implications of the four-coordinate projection and the
planar variation. The final comparison only needs degree eight.
It follows by bounding the square root of the barrier by its tangent. -/
noncomputable section
namespace Strichartz.Free.LineScalar

def b (u : ℝ) : ℝ :=
  min (19/20*u) (min (7/500+91/200*u) (3/125+u/4))

def target (u : ℝ) := max (23/50*u) (b u)

def barrier (z : ℝ) :=
  1-z*(47/100-16/5*z+113/10*z^2-13*z^3)

def aim (d : ℝ) := d*(2/3+4/25*d)

private theorem compare {r δ d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 7/100)
    (he : aim d ≤ r) (hb : (1-δ)^2 ≤ (1-r)^3) : d ≤ δ := by
  have hr : 0 ≤ 1-r := by
    by_contra! h
    have hl := mul_neg_of_pos_of_neg (pow_pos (neg_pos.mpr h) 2) h
    linarith only [hl,hb,sq_nonneg (1-δ)]
  have ha : aim d ≤ 1 := by linarith only [he,hr]
  have h : (1-δ) ≤ (1-r)*(1-r/2) := by
    apply le_of_sq_le_sq _ (mul_nonneg hr (by linarith only [hr]))
    linarith only [hb,mul_nonneg (sq_nonneg (1-r)) (sq_nonneg r)]
  have hi : d ≤ 3/2*aim d-(aim d)^2/2 := by
    have hm : (2/3+4/25*d)^2 ≤ (2/3+4/25*(7/100:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hu]) _
    unfold aim
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg d),sq_nonneg d]
  linarith only [h,hi,mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 3-r-aim d by
    linarith only [ha,hr])]

private theorem comparison (u δ d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 7/100)
    (he : aim d ≤ 1-barrier (u*(2-u)))
    (hb : (1-δ)^2 ≤ barrier (u*(2-u))^3) : d ≤ δ :=
  compare hd hu he (by simpa only [sub_sub_cancel] using hb)

set_option maxHeartbeats 1500000

theorem from_barrier {u δ : ℝ} (hu : 0 ≤ u) (ht : u ≤ 27/200)
    (hb : (1-δ)^2 ≤ barrier (u*(2-u))^3) : target u ≤ δ := by
  have f {x y : ℝ} (hx : x ≤ u) (hy : u ≤ y) (i : ℕ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hx) i)
      (pow_nonneg (sub_nonneg.mpr hy) (8-i))
  apply max_le
  · refine comparison u δ _ (by positivity) (by linarith only [ht]) ?_ hb
    have h := f hu ht
    unfold aim barrier
    linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8]
  unfold b
  rcases le_total u (14/495) with h₁|h₁
  · refine (min_le_left _ _).trans ?_
    refine comparison u δ _ (by positivity) (by linarith only [h₁]) ?_ hb
    have h := f hu h₁
    unfold aim barrier
    linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8]
  refine (min_le_right _ _).trans ?_
  rcases le_total u (2/41) with h₂|h₂
  · refine (min_le_left _ _).trans ?_
    refine comparison u δ _ (by positivity) (by linarith only [h₂]) ?_ hb
    have h := f h₁ h₂
    unfold aim barrier
    linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8]
  refine (min_le_right _ _).trans ?_
  refine comparison u δ _ (by positivity) (by linarith only [ht]) ?_ hb
  have h := f h₂ ht
  unfold aim barrier
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8]

theorem from_four {u δ D : ℝ} (hl : 2/15 ≤ u) (hu : u ≤ 39/250)
    (hd : 3/2*(1-u)^3*u ≤ D) (h : 1-δ ≤ 269/250*(1-D)) : target u ≤ δ := by
  have f (i : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) (4-i))
  apply max_le
  · linarith only [hd,h,f 0,f 1,f 2,f 3,f 4]
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  linarith only [hd,h,f 0,f 1,f 2,f 3,f 4]

theorem from_planar {u δ D : ℝ} (hl : 39/250 ≤ u) (hu : u ≤ 1)
    (hd : D < 29/200 → 29/66*(1-(1-u)^2) ≤ D)
    (h : 1-δ ≤ 269/250*(1-D)) : 1/20 ≤ δ := by
  by_contra! hh
  have h' : D < 29/200 := by linarith only [h,hh]
  linarith only [hd h',h,hh,pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (show 1-u ≤ 211/250 by linarith only [hl]) 2]

theorem endpoint {m D Y : ℝ} (hm : 0 ≤ m) (he : 3/4 ≤ m^2)
    (hd : 9/64*(2*m/(1+m)) ≤ D) (h : Y ≤ 269/250*(1-D)) (hy : 0 ≤ Y) :
    Y ≤ 2339/2500 ∧ Y^2 ≤ barrier (1/4)^3 := by
  have hp : 433/500 ≤ m := by nlinarith only [hm,he]
  have hr : 9/64*(2*(433/500:ℝ)/(1+433/500)) ≤ D := by
    refine le_trans ?_ hd
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hp]
  have hi : Y ≤ 2339/2500 := by linarith only [h,hr]
  exact ⟨hi,(pow_le_pow_left₀ hy hi 2).trans (by norm_num [barrier])⟩

end Strichartz.Free.LineScalar
