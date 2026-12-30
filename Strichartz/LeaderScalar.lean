module

public import Strichartz.SharpExtractCube
import all Strichartz.SharpExtractCube

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The centered product inequality
After integrating against the line variable the error is controlled by its
variance. A third moment inequality supplies the quadratic term in that variance.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Center

def b : ℝ := 3400/3397
def K (u B : ℝ) : ℝ := (2*3397/1000)*(2*u+b*B)
def W (u B : ℝ) : ℝ := 9*(u+b*B)^2-K u B*(2*7047/10000)*B

set_option maxHeartbeats 1500000 in
theorem disc {u B : ℝ} (hB : 0 ≤ B) (hu : 3/10*B ≤ u) :
    B*(W u B)^2 ≤ 4*7047/10000*(516/10000)*(K u B)^2*u^3 := by
  by_cases ht : u ≤ 4/5*B
  · have hx := sub_nonneg.mpr hu
    have hy := sub_nonneg.mpr ht
    unfold W K b
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3), mul_nonneg hx (pow_nonneg hy 4),
      pow_nonneg hy 5]
  · have hx := sub_nonneg.mpr (le_of_not_ge ht)
    unfold W K b
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hB,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hB 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hB 3), mul_nonneg hx (pow_nonneg hB 4),
      pow_nonneg hB 5]

def D (u B : ℝ) := K u B / 4 * (u-b*B)^2
def R (u B M : ℝ) := 516/10000*u^3 + 7047/10000*(M-B^3)

set_option maxHeartbeats 900000 in
theorem control {u B M s : ℝ} (hu : 0 ≤ u) (hB : 0 < B) (hs : 0 ≤ s)
    (hm : (s+B^2)^2 ≤ B*M) :
    0 ≤ D u B ∧ 0 ≤ R u B M ∧ 9*(u^2-(b*B)^2)^2*s ≤ 4*D u B*R u B M := by
  have hk : 0 < K u B := by unfold K b; positivity
  have hM : B^3 ≤ M := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hm,sq_nonneg s,mul_nonneg hs (sq_nonneg B)]
  refine ⟨by unfold D; positivity,by unfold R; have := sub_nonneg.mpr hM; positivity,?_⟩
  have hq : W u B*s*B ≤ K u B*(516/10000*u^3*B + 7047/10000*s^2) := by
    by_cases hv : u ≤ 3/10*B
    · have hw : W u B ≤ 0 := by
        unfold W K b
        linarith only [mul_nonneg hu (sub_nonneg.mpr hv),mul_nonneg hB.le (sub_nonneg.mpr hv),mul_nonneg hu hB.le,sq_nonneg B]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hw hs) hB.le) (by positivity)
    · apply le_of_mul_le_mul_left _ (show 0 < 4*7047/10000*K u B by positivity)
      linarith only [mul_le_mul_of_nonneg_left (disc hB.le (le_of_not_ge hv)) hB.le,
        sq_nonneg (2*7047/10000*K u B*s - W u B*B)]
  have hr : 9*(u+b*B)^2*s ≤ K u B*R u B M := by
    apply le_of_mul_le_mul_left _ hB
    unfold W at hq
    unfold R
    linarith only [hq,mul_le_mul_of_nonneg_left hm hk.le]
  unfold D
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (u-b*B))]

set_option maxHeartbeats 800000 in
theorem centered {u B M s l g r : ℝ} (hu : 0 ≤ u) (hB : 0 < B) (hs : 0 ≤ s)
    (hm : (s+B^2)^2 ≤ B*M) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hl : l^2 ≤ s*g*r) :
    3*(17/10*u^2*B*g + u^2*l) ≤
      3397/1000*u^3*g + 516/10000*u^3*r + 7047/10000*M*r +
      (17/10*b^2*B^3*g - 7047/10000*B^3*r) + 3*(b*B)^2*l := by
  obtain ⟨hd,hR,hp⟩ := control hu hB hs hm
  have hc : 3*(u^2-(b*B)^2)*l ≤ D u B*g + R u B M*r := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 9*(u^2-(b*B)^2)^2 by positivity),
      mul_le_mul_of_nonneg_right hp (mul_nonneg hg hr),sq_nonneg (D u B*g - R u B M*r)]
  unfold D K R b at *
  linarith only [hc]

end Strichartz.Free.Center
