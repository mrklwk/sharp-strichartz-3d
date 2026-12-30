module

public import Strichartz.Schmidt
import all Strichartz.Schmidt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A strict comparison allowing the regularization error

The affine separator from the Schmidt comparison still fits below the
cube-root curve when the latter is multiplied by 999999/1000000.
-/
noncomputable section
namespace Strichartz.Schmidt

theorem line_lt_cube_margin {r : ℝ} (h : 0 ≤ r) (g : r ≤ 1) :
    (line r)^3 < w (coord r)*((999999/1000000:ℝ)*T 1)^3 := by
  have hs := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr g)
  unfold line w coord T
  linarith only [h, sq_nonneg r, hs]

theorem comparison_margin {t x y : ℝ} (ht : 14/25 ≤ t) (ht' : t ≤ 23/25)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : y^3 = w t) :
    0 < Q t ∧ L t x < (999999/1000000:ℝ) * y * T 1 := by
  let u := (25*t-14)/9
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : u ≤ 1 := by dsimp [u]; linarith
  have he : coord u = t := by dsimp [coord, u]; ring
  have hq := Q_pos_coord hu hv
  have h0 := left_endpoint hu hv
  have h1 := right_endpoint hu hv
  have hc := line_lt_cube_margin hu hv
  rw [he] at hq h0 h1 hc
  have hl : L t x < line u := by
    rw [affine]
    have ha : 0 ≤ 1-2*x := by linarith
    have hb : 0 ≤ 2*x := by linarith
    have hmax : max (L t 0) (L t (1/2)) < line u := max_lt h0 h1
    have hle := mul_le_mul_of_nonneg_left (le_max_left (L t 0) (L t (1/2))) ha
    have hre := mul_le_mul_of_nonneg_left (le_max_right (L t 0) (L t (1/2))) hb
    linarith only [hle, hre, hmax]
  rw [← hy, ← mul_pow, mul_left_comm y, ← mul_assoc] at hc
  refine ⟨by linarith only [hq], hl.trans ?_⟩
  exact (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.lt_iff_lt.mp hc

theorem interval_margin {t x X y : ℝ} (ht : 14/25 ≤ t) (ht' : t ≤ 23/25)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : y^3 = w t) (hd : X ≤ d t x) :
    0 < Q t ∧ Q t + A t * middle X x + last t X x < (999999/1000000:ℝ) * y * T 1 := by
  obtain ⟨hq,hlt⟩ := comparison_margin ht ht' hx hx' hy
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hr : 0 ≤ R t := by
    unfold R w
    nlinarith only [ht', ht₀]
  have ha : 0 ≤ A t := by
    have hj : 0 ≤ 1-j t := by unfold j; linarith only [ht']
    unfold A
    positivity
  have hu : 0 ≤ U t := by unfold U; positivity
  refine ⟨hq,lt_of_le_of_lt ?_ hlt⟩
  unfold L middle last
  linarith only [mul_le_mul_of_nonneg_left hd ha, mul_le_mul_of_nonneg_left hd hu]

end Strichartz.Schmidt
