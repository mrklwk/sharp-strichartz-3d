module

public import Strichartz.PlaneCases
import all Strichartz.PlaneCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A narrower arc problem for the leading Schmidt product

The product bound controls the signed term through `J d.G` and the planar
concentration. A lower bound on the cube root leaves a polynomial. On each
interval the powers of the two nonnegative distances to its endpoints give
exact certificates. On the final interval we also use the upper bound on
the mixed plane term.

`Gauss.arc_iff_narrow` is a reduction. The narrower arc estimate itself
remains a hypothesis of `Gauss.compact_from_narrow`. -/
noncomputable section
namespace Strichartz.Free
namespace ArcNarrow
open Schmidt

def loss (t c u x : ℝ) :=
  Q t*c + A t*middle u x + last t u x -
    999999/1000000*(1+303/1000*t^2)*T 1

set_option maxHeartbeats 1000000

theorem cube {t y : ℝ} (ht : 0 ≤ t) (hu : t < 281/500) (hy : 0 < y) (he : y^3 = w t) :
    1+303/1000*t^2 ≤ y := by
  have hs := pow_le_pow_left₀ ht hu.le 2
  have hc : (1+303/1000*t^2)^3 ≤ y^3 := by
    rw [he,w]
    linarith only [sq_nonneg t,mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      mul_le_mul_of_nonneg_left hs (pow_nonneg ht 4)]
  exact le_of_not_gt fun hn => (pow_lt_pow_left₀ hn hy.le (by decide : 3 ≠ 0)).not_ge hc

theorem large {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 53/200) :
    loss t (947/1000) (171/200) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,Schmidt.U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem small {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 6/25) :
    loss t (95/100) (429/500) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,Schmidt.U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem head {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 23/50) :
    loss t (915/1000) (81/100) (1/2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,Schmidt.U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem high {t : ℝ} (hl : 23/50 ≤ t) (hu : t ≤ 281/500) :
    loss t (915/1000) (81/100) (1/2) + 28/100*(19/100+t^4/2-t^2) < 0 := by
  have h (i j : ℕ) := mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) i)
    (pow_nonneg (sub_nonneg.mpr hu) j)
  simp only [loss,middle,last,Q,T,Schmidt.U,A,R,j,w]
  linarith only [h 0 6,h 1 5,h 2 4,h 3 3,h 4 2,h 5 1,h 6 0]

theorem mono {t c u x v : ℝ} (ha : 0 ≤ A t) (hh : u ≤ v) (hx : x ≤ 1/2) :
    loss t c u x ≤ loss t c v (1/2) := by
  have hu : 0 ≤ Schmidt.U t := by unfold Schmidt.U; positivity
  unfold loss middle last
  linarith only [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hh hu, mul_le_mul_of_nonneg_left hx (sq_nonneg t)]

theorem high_limit {t u x : ℝ} (hl : 23/50 ≤ t) (ht : t < 281/500)
    (ha : 0 ≤ A t) (hh : u ≤ 81/100) (hx : x ≤ 1/2)
    (hm : x*(2*t^2*(1+t^2)) ≤ 1-u+3/2*t^4) :
    loss t (915/1000) u x < 0 := by
  have ht₀ : 0 ≤ t := by linarith only [hl]
  have h₂ := pow_le_pow_left₀ ht₀ ht.le 2
  have hj : 77/100 ≤ j t := by unfold j; linarith only [hl]
  have hr : 4/5 ≤ R t := by unfold R w; linarith only [h₂]
  have hu : 28/100 ≤ 112867/300000 * (2*Schmidt.U t) := by
    unfold Schmidt.U
    have hu₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 77/100) hj 2
    have hu₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hr 2
    linarith only [mul_le_mul hu₁ hu₂ (by norm_num) (sq_nonneg _)]
  have hi : 28/100*(2*t^2*(1+t^2)) ≤ 112867/300000*(2*t^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),sq_nonneg t]
  have he := high hl ht.le
  unfold loss middle last at he ⊢
  linarith only [he,hm,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hx ha]

end ArcNarrow

open Gauss Lens Variational SmoothMax ArcNarrow
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}

def Narrow : Prop :=
  81/100 < d.headPlane ∧ d.first^2 < 19/20 ∧
    0 < loss d.t (1/3+5000/6969*d.headPlane) d.headPlane d.mixedPlane ∧
    ((29/200 ≤ 1-d.headPlane ∧ 53/200 < d.t) ∨
    (1-d.headPlane < 29/200 ∧ 6/25 < d.t ∧ d.Separated))

theorem Narrow.remaining (h : d.Narrow) : d.Remaining := by
  rcases h.2.2.2 with ⟨hd,ht⟩|⟨hd,ht,hs⟩
  · exact .inl ⟨hd,by linarith only [ht]⟩
  · exact .inr ⟨hd,by linarith only [ht],hs⟩

variable [Countable ι] [Nonempty ι]
set_option maxHeartbeats 1000000

theorem loss_pos (h : LateMaximum n F) {c : ℝ} (hc : J d.G ≤ c * value J) :
    0 < loss d.t c d.headPlane d.mixedPlane := by
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ht := (d.leader h).2
  obtain ⟨ha,hq⟩ := ArcTest.signs ht₀ ht
  let y := (Schmidt.w d.t) ^ ((3:ℝ)⁻¹)
  have hw : 0 < Schmidt.w d.t := by unfold Schmidt.w; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have he : y^3 = Schmidt.w d.t := by
    simpa [y] using Real.rpow_inv_natCast_pow (n := 3) hw.le (by decide)
  have hu := d.late_signed h hy he
  rw [d.free_split] at hu
  have hm := d.center_bound
  unfold centerEstimate at hm
  have h₂ := d.quadratic_bound
  unfold quadraticEstimate at h₂
  have hr := mul_le_mul_of_nonneg_left (cube ht₀ ht hy he) law.value_pos.le
  apply lt_of_mul_lt_mul_left _ law.value_pos.le
  unfold loss
  rw [Schmidt.constants.1] at hu ⊢
  linarith only [hu,h₂,hr,mul_le_mul_of_nonneg_left hc hq,mul_le_mul_of_nonneg_left hm ha]

theorem head_strong (h : LateMaximum n F) (hm : d.MixedLimit) :
    81/100 < d.headPlane := by
  by_contra! hh
  have hc : J d.G ≤ 915/1000 * value J := by
    linarith only [d.leading_product_upper,Extract.lower_K,hh]
  have hl := d.loss_pos h hc
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ht := (d.leader h).2
  have ha := (ArcTest.signs ht₀ ht).1
  rcases le_or_gt d.t (23/50) with hu|hu
  · exact (ArcNarrow.head ht₀ hu).not_ge (hl.le.trans (ArcNarrow.mono ha hh d.mixedPlane_half))
  have hx := (le_min_iff.mp (le_min_iff.mp hm).2).1
  have ht' : 0 < d.t := by linarith only [hu]
  exact hl.not_ge (high_limit hu.le ht ha hh d.mixedPlane_half
    ((le_div_iff₀ (by positivity : 0 < 2*d.t^2*(1+d.t^2))).mp hx)).le

theorem arc_curve (h : LateMaximum n F) (hm : d.MixedLimit) :
    0 < loss d.t (1/3+5000/6969*d.headPlane) d.headPlane d.mixedPlane := by
  have hh : 0 ≤ d.headPlane := by linarith only [d.head_strong h hm]
  apply d.loss_pos h
  linarith only [d.leading_product_upper,mul_le_mul_of_nonneg_right Extract.lower_K hh]

theorem narrow (h : LateMaximum n F) (hm : d.MixedLimit) (hr : d.Remaining) :
    d.Narrow := by
  have ht₀ : 0 ≤ d.t := div_nonneg (Real.sqrt_nonneg _) d.first_pos.le
  have ha := (ArcTest.signs ht₀ (d.leader h).2).1
  have hmass (ht : 6/25 < d.t) : d.first^2 < 19/20 := by
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/25) ht.le 2
    linarith only [d.scale_id,mul_le_mul_of_nonneg_left hi (sq_nonneg d.first)]
  refine ⟨d.head_strong h hm,?_⟩
  rcases hr with ⟨hd,_⟩|⟨hd,_,hs⟩
  · have ht : 53/200 < d.t := by
      by_contra! hu
      have hh : d.headPlane ≤ 171/200 := by linarith only [hd]
      have hc : J d.G ≤ 947/1000 * value J := by
        linarith only [d.leading_product_upper,Extract.lower_K,hh]
      exact (ArcNarrow.large ht₀ hu).not_ge ((d.loss_pos h hc).le.trans
        (ArcNarrow.mono ha hh d.mixedPlane_half))
    exact ⟨hmass (by linarith only [ht]),d.arc_curve h hm,.inl ⟨hd,ht⟩⟩
  · have ht : 6/25 < d.t := by
      by_contra! hu
      obtain ⟨_,_,_,hlo,_⟩ := hs
      unfold ArcBounds.lo at hlo
      have hh : d.headPlane ≤ 429/500 := by
        linarith only [hlo,pow_le_pow_left₀ ht₀ hu 2]
      have hc : J d.G ≤ 95/100 * value J := by
        linarith only [d.leading_product_upper,Extract.lower_K,hh]
      exact (ArcNarrow.small ht₀ hu).not_ge ((d.loss_pos h hc).le.trans
        (ArcNarrow.mono ha hh d.mixedPlane_half))
    exact ⟨hmass ht,d.arc_curve h hm,.inr ⟨hd,ht,hs⟩⟩

end Decomposition

namespace Gauss

def NarrowArc : Prop :=
  ∀ (n : ℕ) (F : H) (ι : Type) [Countable ι] [Nonempty ι] (d : Decomposition F ι),
    LateMaximum n F → 19/25 < d.first^2 → d.t < 281/500 → d.MixedLimit →
    d.Narrow → Large F ∨ PlaneLarge F

theorem arc_iff_narrow : ArcEstimate ↔ NarrowArc := by
  constructor
  · intro he n F ι hi hn d h ha hb hm hr
    exact he n F ι d h ha hb hm (Decomposition.Narrow.remaining d hr)
  · intro he n F ι hi hn d h ha hb hm hr
    exact he n F ι d h ha hb hm (d.narrow h hm hr)

theorem compact_from_narrow (hl : LineIdentification) (hs : SignedEstimate)
    (hd : Stability.Data) (ht : Stability.Table) (he : NarrowArc) : CompactOverlap :=
  compact_from_components hl hs hd ht (arc_iff_narrow.mpr he)

end Gauss
end Strichartz.Free
