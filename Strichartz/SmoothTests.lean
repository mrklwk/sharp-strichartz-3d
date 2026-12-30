module

public import Strichartz.SmoothConcentration
import all Strichartz.SmoothConcentration
public import Strichartz.SmoothNormalize
import all Strichartz.SmoothNormalize
public import Strichartz.Schmidt
import all Strichartz.Schmidt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The normalized Schmidt tests for an actual compact maximum

The only choice in the normalized inequality is a single tail index.
The original series may have any finite or countable number of terms.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def headRatio : ℝ := d.planeAvg o₁ / d.first^2
def headPlane : ℝ := d.X o₁ o₁
def mixedPlane : ℝ := (d.headRatio-d.headPlane) / d.t^2
def fourthRatio : ℝ := d.tailFourth / d.first^2
def ratioZ : ℝ := (1+d.fourthRatio^2-d.headRatio)/d.fourthRatio^2

theorem head_le : d.first^2 * d.headPlane ≤ d.planeAvg o₁ :=
  le_hasSum (d.planeAvg_sum o₁) o₁ (fun _ _ => mul_nonneg (sq_nonneg _) (d.X_nonneg _ _))

theorem tail_ratio_sq : d.t^2 = (1-d.first^2)/d.first^2 := by
  unfold t tail
  rw [div_pow,Real.sq_sqrt (sub_nonneg.mpr d.first_sq_le)]

theorem mixedPlane_half [Nonempty ι] : d.mixedPlane ≤ 1/2 := by
  have ht : 0 < d.t^2 := pow_pos (div_pos d.tail_pos d.first_pos) 2
  have hl := pow_pos d.first_pos 2
  unfold mixedPlane headRatio headPlane
  rw [div_le_iff₀ ht, d.tail_ratio_sq]
  rw [sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [d.planeAvg_linear]

variable [Countable ι] [Nonempty ι]

theorem normalized_tests (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hc : 0 < oscValue (A n F)) (hk : 1391/2000 < 4*√3*(π*oscValue (A n F))^3) :
    ∃ T : ℝ, SchmidtTests (d.first^2) d.t d.mixedPlane (1-d.headPlane) d.fourthRatio
      d.headRatio T (fun i : ι => d.a (.inr i)^2 / d.first^2)
      (fun i : ι => d.planeAvg (.inr i) / d.first^2) := by
  obtain ⟨M,hs,hp⟩ := d.avgSum ho
  have ht : HasSum (fun i : ι => d.a (.inr i)^2 * d.planeAvg (.inr i))
      (M - d.first^2 * d.planeAvg o₁) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) hs
  have hu := (d.concentration hm ho hc hk).2.2
  have hx : 0 < d.headPlane := lt_trans (by norm_num) hu
  refine ⟨(M-d.first^2*d.planeAvg o₁)/(d.first^2)^2,
    Smooth.normalize_schmidt (w := fun i : ι => d.a (.inr i)^2)
      (a := fun i => d.planeAvg (.inr i)) (pow_pos d.first_pos 2)
      (d.exact_planeAvg_pos hm hc o₁) hk (fun i => pow_pos (d.positive _) 2)
      (fun i => d.exact_planeAvg_pos hm hc _)
      (fun i => pow_le_pow_left₀ (d.positive (.inr i)).le (d.leading _) 2) ?_ d.tail_ratio_sq
      d.tail_mass (Real.sqrt_nonneg _) d.tail_fourth_sum ht
      (hp.trans_eq d.purity_split) hx (d.X_le _ _) d.head_le (d.planeAvg_sq_total hs _)
      ?_ ?_ ?_⟩
  · exact pow_pos (div_pos d.tail_pos d.first_pos) _
  · rw [← pow_mul]; exact d.exact_single hm hc o₁
  · intro i
    rw [← pow_mul]
    exact d.exact_single hm hc (.inr i)
  · intro i
    exact d.exact_pair hm hc (i := o₁) (j := .inr i) (by simp)

theorem pair_at_max (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hc : 0 < oscValue (A n F)) (hk : 1391/2000 < 4*√3*(π*oscValue (A n F))^3) :
    SchmidtPair (d.first^2) d.t d.mixedPlane (1-d.headPlane) d.fourthRatio
      d.headRatio d.ratioZ := by
  obtain ⟨T,h⟩ := d.normalized_tests hm ho hc hk
  exact h.toPair

theorem deficit_at_max (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hc : 0 < oscValue (A n F)) (hk : 1391/2000 < 4*√3*(π*oscValue (A n F))^3) :
    7/5 < d.ratioZ ∧ d.mixedPlane ≤ min (1/2) (7*(1-d.headPlane)/(9*d.t^2)) ∧
    (d.first^2 ≤ 19/25 → 31/20 < d.ratioZ ∧
      d.headPlane ≤ 1-42/31*d.t^2*d.mixedPlane-11/31*d.t^4*(2*d.mixedPlane/3-1/9)) := by
  have h := d.pair_at_max hm ho hc hk
  refine ⟨h.z_gt,le_min d.mixedPlane_half h.x_bound,fun hu => ⟨h.z_strong hu,?_⟩⟩
  simpa only [sub_sub_cancel] using h.deficit hu

end Strichartz.Free.Decomposition
