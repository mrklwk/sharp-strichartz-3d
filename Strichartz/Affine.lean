module

public import Strichartz.Schmidt
import all Strichartz.Schmidt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Endpoint reductions for Section 7

For fixed t the upper bound on the tested quantity has the form J − B D + X x.
The Schmidt bound is the minimum of three affine functions of D. Here we
prove the reductions to endpoints and the two crossing points. This leaves
the signs at those points as functions of the remaining parameters.
-/

noncomputable section
namespace Strichartz.Affine

def obj (J B X D x : ℝ) : ℝ := J - B*D + X*x
def cut (a b D : ℝ) : ℝ := a + b*D
def cap (a b c d D : ℝ) : ℝ := min (cut a b D) (cut c d D)

variable {J B X D x L U a b c d C t : ℝ}

/-- Either endpoint controls an affine function, according to its slope. -/
theorem one_cut (hX : 0 ≤ X) (hL : L ≤ D) (hU : D ≤ U) (hx : x ≤ cut a b D)
    (left : obj J B X L (cut a b L) < 0)
    (right : obj J B X U (cut a b U) < 0) :
    obj J B X D x < 0 := by
  have h := mul_le_mul_of_nonneg_left hx hX
  unfold obj at *
  unfold cut at *
  rcases le_total (X*b-B) 0 with hneg | hpos
  · linarith only [h, left, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hL)]
  · linarith only [h, right, mul_nonneg hpos (sub_nonneg.mpr hU)]

private theorem cap_left (hs : d ≤ b) (he : cut a b C = cut c d C) (h : D ≤ C) :
    cap a b c d D = cut a b D := by
  unfold cap
  apply min_eq_left
  unfold cut at *
  linarith only [he, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]

private theorem cap_right (hs : d ≤ b) (he : cut a b C = cut c d C) (h : C ≤ D) :
    cap a b c d D = cut c d D := by
  unfold cap
  apply min_eq_right
  unfold cut at *
  linarith only [he, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]

/-- The crossing need be checked only when it belongs to the interval.
Equal slopes and degenerate intervals are allowed. -/
theorem two_cuts (hX : 0 ≤ X) (hL : L ≤ D) (hU : D ≤ U) (hx : x ≤ cap a b c d D)
    (hs : d ≤ b) (he : cut a b C = cut c d C)
    (left : obj J B X L (cap a b c d L) < 0)
    (right : obj J B X U (cap a b c d U) < 0)
    (cross : L ≤ C → C ≤ U → obj J B X C (cut a b C) < 0) :
    obj J B X D x < 0 := by
  rcases le_total D C with h | h
  · rw [cap_left hs he h] at hx
    rw [cap_left hs he (hL.trans h)] at left
    rcases le_total C U with hi | hi
    · exact one_cut hX hL h hx left (cross (hL.trans h) hi)
    · rw [cap_left hs he hi] at right
      exact one_cut hX hL hU hx left right
  · rw [cap_right hs he h] at hx
    rw [cap_right hs he (h.trans hU)] at right
    rcases le_total L C with hi | hi
    · have mid := cross hi (h.trans hU)
      rw [he] at mid
      exact one_cut hX h hU hx mid right
    · rw [cap_right hs he hi] at left
      exact one_cut hX hL hU hx left right

def planar (t D : ℝ) := (D + 3/2*t^4)/(2*t^2*(1+t^2))
def pair (t D : ℝ) := 7*D/(9*t^2)
def crossLarge (t : ℝ) := t^2-t^4/2
def crossSmall (t : ℝ) := 27*t^4/(10+28*t^2)
def crossValue (t : ℝ) := 21*t^2/(10+28*t^2)

theorem crossing_large (ht : 0 < t) : planar t (crossLarge t) = 1/2 := by
  unfold planar crossLarge
  field_simp
  ring

theorem crossing_small (ht : 0 < t) :
    pair t (crossSmall t) = crossValue t ∧ planar t (crossSmall t) = crossValue t := by
  unfold planar pair crossValue crossSmall
  constructor <;> field_simp <;> ring

private def α (t : ℝ) := (3/2*t^4)/(2*t^2*(1+t^2))
private def σ (t : ℝ) := 1/(2*t^2*(1+t^2))
private def τ (t : ℝ) := 7/(9*t^2)

private theorem cut_planar (t D : ℝ) : cut (α t) (σ t) D = planar t D := by
  unfold cut α σ planar
  ring

private theorem cut_pair (t D : ℝ) : cut 0 (τ t) D = pair t D := by
  unfold cut τ pair
  ring

/-- Large deficit, including every D ≥ L. The coefficient of D is nonpositive
once the constant branch is active. In the manuscript L = 29/200. -/
theorem large_deficit (ht : 0 < t) (hB : 0 ≤ B) (hX : 0 ≤ X) (hL : L ≤ D)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (left : obj J B X L (min (1/2) (planar t L)) < 0)
    (cross : L ≤ crossLarge t → obj J B X (crossLarge t) (1/2) < 0) :
    obj J B X D x < 0 := by
  have hhalf := hx.trans (min_le_left _ _)
  have he : cut (α t) (σ t) (crossLarge t) = cut (1/2) 0 (crossLarge t) := by
    rw [cut_planar, crossing_large ht]
    simp [cut]
  have hs : 0 ≤ σ t := by unfold σ; positivity
  have hleft : obj J B X L (cap (α t) (σ t) (1/2) 0 L) < 0 := by
    simpa only [cap, cut_planar, show cut (1/2) 0 L = 1/2 by simp [cut],
      min_comm (planar t L) (1/2)] using left
  rcases le_total (crossLarge t) L with hl | hl
  · rw [cap_right hs he hl] at hleft
    simp only [cut, zero_mul, add_zero] at hleft
    unfold obj at *
    linarith only [hleft, mul_nonneg hB (sub_nonneg.mpr hL),
      mul_le_mul_of_nonneg_left hhalf hX]
  · have hmid := cross hl
    rcases le_total D (crossLarge t) with hd | hd
    · rw [cap_left hs he hl] at hleft
      have hx' : x ≤ cut (α t) (σ t) D := by
        rw [cut_planar]
        exact ((le_min_iff.mp hx).2.trans (min_le_left _ _))
      apply one_cut hX hL hd hx' hleft
      rwa [cut_planar, crossing_large ht]
    · unfold obj at *
      linarith only [hmid, mul_nonneg hB (sub_nonneg.mpr hd),
        mul_le_mul_of_nonneg_left hhalf hX]

/-- Small deficit. Here the minimum of the two nonconstant bounds is used,
with the crossing given by the rational functions above. -/
theorem small_deficit (ht : 0 < t) (hX : 0 ≤ X) (hL : L ≤ D) (hU : D ≤ U)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (left : obj J B X L (min (planar t L) (pair t L)) < 0)
    (right : obj J B X U (min (planar t U) (pair t U)) < 0)
    (cross : L ≤ crossSmall t → crossSmall t ≤ U →
      obj J B X (crossSmall t) (crossValue t) < 0) :
    obj J B X D x < 0 := by
  have hcap (z : ℝ) : cap 0 (τ t) (α t) (σ t) z = min (planar t z) (pair t z) := by
    rw [cap, cut_pair, cut_planar, min_comm]
  have hs : σ t ≤ τ t := by
    unfold σ τ
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [sq_nonneg t, sq_nonneg (t^2)]
  obtain ⟨hp, hq⟩ := crossing_small ht
  have he : cut 0 (τ t) (crossSmall t) = cut (α t) (σ t) (crossSmall t) := by
    rw [cut_pair, cut_planar, hp, hq]
  refine two_cuts hX hL hU ?_ hs he ?_ ?_ ?_
  · rw [hcap]
    exact (le_min_iff.mp hx).2
  · rwa [hcap]
  · rwa [hcap]
  · rw [cut_pair, hp]
    exact cross

/-- The planar stability bound and the projection restriction imply precisely
the lower endpoint for D and the left endpoint of the two-arc t intervals. -/
theorem small_range {m : ℝ} (ht : 0 ≤ t) (hm : m ≤ 1)
    (hp : m < 639/1000*(1+t^2)) (hs : 29/66*(1-m) ≤ D)
    (hD : D < 29/200) :
    439/1000*(1-639/1000*(1+t^2)) < D ∧ 109/500 < t := by
  have hl : 439/1000*(1-639/1000*(1+t^2)) < D := by
    linarith only [hp, hs, hm]
  refine ⟨hl, ?_⟩
  by_contra! hu
  have hq := pow_le_pow_left₀ ht hu 2
  linarith only [hD, hl, hq]

/-- On the small-deficit interval only the two endpoint signs and,
when it occurs, one crossing sign remain to be established for each t. -/
theorem small_case {m : ℝ} (ht : 0 ≤ t) (hm : m ≤ 1)
    (hp : m < 639/1000*(1+t^2)) (hs : 29/66*(1-m) ≤ D)
    (hD : D < 29/200) (hX : 0 ≤ X)
    (hx : x ≤ min (1/2) (min (planar t D) (pair t D)))
    (left : let L := 439/1000*(1-639/1000*(1+t^2))
            obj J B X L (min (planar t L) (pair t L)) < 0)
    (right : obj J B X (29/200) (min (planar t (29/200)) (pair t (29/200))) < 0)
    (cross : 439/1000*(1-639/1000*(1+t^2)) ≤ crossSmall t →
      crossSmall t ≤ 29/200 → obj J B X (crossSmall t) (crossValue t) < 0) :
    109/500 < t ∧ obj J B X D x < 0 := by
  obtain ⟨hl, ht'⟩ := small_range ht hm hp hs hD
  exact ⟨ht', small_deficit (by linarith only [ht']) hX hl.le hD.le hx left right cross⟩

end Strichartz.Affine
