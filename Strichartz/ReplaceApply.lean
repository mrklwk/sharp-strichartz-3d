module

public import Strichartz.ReplaceDirection
import all Strichartz.ReplaceDirection
public import Strichartz.ArcJointRanges
import all Strichartz.ArcJointRanges

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Excluding large planar deficit by the weighted integral estimate. -/
noncomputable section
namespace Strichartz.Schmidt.Replace

/-- Integral estimate in the variables of the Gaussian multiplier inequality.
The variable r represents e/u, or zero when u is zero. The cross term I
includes the factor 1/√m. -/
def IntegralBound (t s D x z : ℝ) :=
  ∃ b I r : ℝ, 0 ≤ b ∧ b ≤ 1/2-x ∧ 0 ≤ I ∧ I^2 ≤ D*s*b ∧ 2*b ≤ r ∧
    z ≤ upper t s D x + 2*|A*q t s-E| *t*I +
      t^2*r*s*((A-E)/2+B-F) - (F-H)*t^2*r

theorem reduce {t s D x z : ℝ} (ht : 0 < t) (hu : t ≤ 281/500)
    (hs : 0 ≤ s) (hl : s ≤ 44/1000) (h : IntegralBound t s D x z) :
    Error t s D x z := by
  obtain ⟨b,I,r,hb,hx,hi,hi',hr,hz⟩ := h
  refine ⟨b,I,hb,hx,hi,hi',?_⟩
  have he : 0 ≤ A*q t s-E := by
    unfold A q E a W w
    linarith only [mul_le_mul (pow_le_pow_left₀ ht.le hu 2) hl hs (by norm_num),
      pow_le_pow_left₀ ht.le hu 2,hl]
  rw [abs_of_nonneg he] at hz
  have hp : 0 ≤ r := by linarith only [hr,hb]
  unfold A E B F H at hz
  unfold A E
  linarith only [hz,mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg t) hp),
    mul_le_mul_of_nonneg_left hr (sq_nonneg t),mul_nonneg (sq_nonneg t) hb]

end Strichartz.Schmidt.Replace
namespace Strichartz.Free.Decomposition
open Gauss Schmidt.Replace
variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
  {n : ℕ} {a : ℂ} {p : LineH}

def Multiplier (p : LineH) :=
  IntegralBound d.t (d.ratio p) (1-d.headPlane) d.mixedPlane (d.replaceCost p)

theorem replace_excludes {e S : ℝ} (h : LateMaximum n F) (hm : d.MixedLimit)
    (hp : d.BestLine a p) (hd : 29/200 ≤ 1-d.headPlane)
    (hu : d.miss p ≤ 41/1000) (he : 0 ≤ e) (hs : 0 < S) (hS : S ≤ 44/1000)
    (hr : d.ratio p ≤ S) (h₀ : At d.t 0 e) (h₁ : At d.t S e) :
    ¬d.Multiplier p := by
  intro hh
  have ht := (d.leader h).2.le
  have ht₀ : 0 < d.t := div_pos d.tail_pos d.first_pos
  have hs₀ : 0 ≤ d.ratio p := div_nonneg (d.miss_nonneg hp.1) (sq_nonneg _)
  obtain ⟨y,hy,hE,hM⟩ := d.replace_lower h hp hd hu
  have hb := necessary (reduce ht₀ ht hs₀ (hr.trans hS) hh) ht₀ ht hs₀ (hr.trans hS)
    (by linarith only [hd]) (sub_le_self _ (d.X_nonneg _ _)) he hy hE hM
  obtain ⟨hx,hx'⟩ := le_min_iff.mp hm
  obtain ⟨hp',hc⟩ := le_min_iff.mp hx'
  exact hb.not_ge (chord h₀ h₁ hs₀ hr hs hd hx (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hp') (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hc))

/-- Only three thresholds of the second line deficit are used. -/
def LineLevels (p : LineH) :=
  (41/1000 ≤ d.miss p → 326/10000 ≤ d.gap₁₀) ∧
  (34/1000 ≤ d.miss p → 294/10000 ≤ d.gap₁₀) ∧
  (28/1000 ≤ d.miss p → 266/10000 ≤ d.gap₁₀)

omit [Countable ι] [Nonempty ι] in
theorem line_levels (hb : min (95/100*d.miss p)
    (min (14/1000+455/1000*d.miss p) (24/1000+25/100*d.miss p)) ≤ d.gap₁₀) :
    d.LineLevels p := by
  simp only [LineLevels]
  rw [min_le_iff,min_le_iff] at hb
  rcases hb with h|h|h <;> refine ⟨?_,?_,?_⟩ <;> intro hu <;> linarith only [hu,h]

end Strichartz.Free.Decomposition
