module

public import Strichartz.SharpExtractSchmidt
import all Strichartz.SharpExtractSchmidt
public import Strichartz.SharpExtractWidth
import all Strichartz.SharpExtractWidth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Extracting a common-width Gaussian from the leading Schmidt factors

A combined overlap of 5/3 suffices in the full range t < 3/5.
The exact t-dependent bound remains available for the two-arc argument.
-/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Strichartz.Free
open ArcBounds

namespace Gauss

def Large (F : H) : Prop := ∃ g : H, Gaussian g ∧ 191/1000 < ‖⟪F,g⟫_ℂ‖^2

theorem sumLimit_lt : sumLimit (3/5) < 5/3 := by
  have hr : 0 ≤ radius (3/5) := Real.sqrt_nonneg _
  have hr' : radius (3/5) < 23/45 := by
    unfold radius
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 23/45)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [sumLimit,if_neg (by linarith only [hr] : ¬(1+radius (3/5) ≤ 2*(1-3/5)))]
  have he : √((radius (3/5)+3/5)/(1+3/5)) < 5/6 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 5/6)).mp
    rw [Real.sq_sqrt (by positivity),div_lt_iff₀ (by norm_num)]
    linarith only [hr']
  linarith only [he]

end Gauss

namespace Decomposition
open Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {p : PlaneH} {q : LineH}
  {a : ℂ} {n : ℕ}

theorem overlap_constraint (h : ¬ Large F) (hp : Width a p) (hq : Width a q) :
    d.planeHit p * d.lineHit q -
      d.t*√((1-d.planeHit p^2)*(1-d.lineHit q^2)) ≤ radius d.t :=
  d.small_product hp.1 hq.1 (le_of_not_gt fun hc => h ⟨_,hp.product hq,hc⟩)

theorem overlap_sum_constraint (h : ¬ Large F) (hp : Width a p) (hq : Width a q)
    {T : ℝ} (ht : d.t ≤ T) (hT : T < 1) :
    d.planeHit p + d.lineHit q ≤ sumLimit T := by
  have h₁ : d.planeHit p ≤ 1 := by
    unfold planeHit
    simpa only [d.plane.norm_eq_one,hp.1,one_mul] using
      (norm_inner_le_norm (𝕜 := ℂ) (d.g (.inl ())) p)
  have h₂ : d.lineHit q ≤ 1 := by
    unfold lineHit
    simpa only [d.line.norm_eq_one,hq.1,one_mul] using
      (norm_inner_le_norm (𝕜 := ℂ) (d.v (.inl ())) q)
  have h₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  exact overlap_sum (norm_nonneg _) h₁ (norm_nonneg _) h₂ h₀ ht hT
    (d.overlap_constraint h hp hq)

theorem extract_of_sum [Countable ι] (hm : LateMaximum n F)
    (hp : Width a p) (hq : Width a q)
    (hs : 5/3 ≤ d.planeHit p + d.lineHit q) : Large F := by
  by_contra h
  exact sumLimit_lt.not_ge (hs.trans
    (d.overlap_sum_constraint h hp hq (d.direct_weight hm).2.le (by norm_num)))

end Decomposition
end Strichartz.Free
