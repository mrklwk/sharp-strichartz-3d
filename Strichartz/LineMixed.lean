module

public import Strichartz.LineHeight
import all Strichartz.LineHeight
public import Strichartz.LineCurve
import all Strichartz.LineCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reduction of the mixed norm estimate to a projection bound and
a derivative estimate on the actual normalized variation. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open LineScalar Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def FourProjection (p : LineH) :=
  ∀ z : ℝ, 0 < z → z ≤ 1 →
    3/4*(1-z)*z*(2*(1-d.miss p)/(1+(1-d.miss p))) ≤ Stability.D (d.planeCurve p z)

def VariationBound (p : LineH) :=
  let L := fun z => height (d.planeCurve p z)
  ∀ z : ℝ, 0 < z → z ≤ 1/4 → ∃ v, HasDerivAt L v z ∧
    5/3*(L z-(1-z)^(2/3:ℝ)*LineScalar.R (z/(1-z))) ≤ z*v

theorem original_four (hp : d.BestLine a p) (hu : 0 < d.miss p) (hf : d.FourProjection p) :
    3/2*(1-d.miss p)^3*d.miss p ≤ Stability.D (lineSquare (d.v o₁)) := by
  have hm : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; positivity
  have he : d.miss p*(2-d.miss p) = 1-(1-d.miss p)^2 := by ring
  have hx := hf (d.miss p*(2-d.miss p)) (by rw [he]; exact d.direction_pos p hu) (he.trans_le (sub_le_self _ (sq_nonneg _)))
  rw [d.curve_at hp hu] at hx
  refine le_trans (le_of_eq ?_) hx
  have hs : 1+(1-d.miss p) ≠ 0 := by positivity
  field_simp
  ring

theorem curve_endpoint (hp : d.BestLine a p) (hu : 0 < d.miss p)
    (hm : 3/4 ≤ (1-d.miss p)^2) (hf : d.FourProjection p) :
    height (d.planeCurve p (1/4)) ≤ barrier (1/4) := by
  have hn : 0 ≤ 1-d.miss p := by rw [miss,sub_sub_cancel]; positivity
  have hd := hf (1/4) (by norm_num) (by norm_num)
  have hy := moment_ceiling (d.curve_unit hp hu (z:=1/4) (by norm_num) (by norm_num))
  have hh := (endpoint hn hm (by linarith only [hd]) hy (moment_nonneg _)).2
  by_contra! h
  have h' := pow_lt_pow_left₀ h (by norm_num [barrier]) (by decide : 3 ≠ 0)
  rw [height_cube] at h'
  exact h'.not_ge hh

theorem curve_barrier (hp : d.BestLine a p) (hu : 0 < d.miss p)
    (hm : 3/4 ≤ (1-d.miss p)^2) (hf : d.FourProjection p) (hv : d.VariationBound p) :
    (1-d.gapG)^2 ≤ barrier (d.miss p*(2-d.miss p))^3 := by
  have he : d.miss p*(2-d.miss p) = 1-(1-d.miss p)^2 := by ring
  have hb := propagate (fun z => height (d.planeCurve p z)) (d.curve_endpoint hp hu hm hf) hv
    (z:=d.miss p*(2-d.miss p)) (by rw [he]; exact d.direction_pos p hu)
    (by linarith only [he,hm])
  rw [d.curve_at hp hu] at hb
  rw [← d.line_height]
  exact pow_le_pow_left₀ (by unfold LineScalar.height; positivity) hb 3

theorem mixed_curve (hp : d.BestLine a p) (hu : d.miss p ≤ 39/250)
    (hf : 0 < d.miss p → d.FourProjection p)
    (hv : 0 < d.miss p → 3/4 < (1-d.miss p)^2 → d.VariationBound p) :
    target (d.miss p) ≤ d.gapG := by
  rcases (d.miss_nonneg hp.1).eq_or_lt with h|h
  · rw [d.exact_line hp h.symm,← h]
    norm_num [target,LineScalar.b]
  rcases le_or_gt ((1-d.miss p)^2) (3/4) with hm|hm
  · have hl : 2/15 ≤ d.miss p := by
      by_contra! hx
      nlinarith only [hm,hx]
    exact from_four hl hu (d.original_four hp h (hf h)) d.gaussian_ceiling
  have hl : d.miss p ≤ 27/200 := by
    by_contra! hx
    nlinarith only [hm,hx,hu]
  exact from_barrier h.le hl (d.curve_barrier hp h hm.le (hf h) (hv h hm))

end Strichartz.Free.Decomposition
