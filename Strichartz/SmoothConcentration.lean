module

public import Strichartz.SmoothBound
import all Strichartz.SmoothBound
public import Strichartz.SmoothTailScalar
import all Strichartz.SmoothTailScalar
public import Strichartz.SmoothPlanarCS
import all Strichartz.SmoothPlanarCS

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Concentration of the leading plane for compact maxima at the Gaussian level

The proof also covers rank one. When the tail is empty its fourth-power
sum vanishes, so the two-term test is unused.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free
open Lens Variational SmoothMax
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem planeAvg_linear :
    d.planeAvg o₁ ≤ d.first^2 * d.X o₁ o₁ + (1-d.first^2)/2 := by
  have ht : HasSum (fun i : ι => d.a (.inr i)^2 * d.X o₁ (.inr i))
      (d.planeAvg o₁ - d.first^2 * d.X o₁ o₁) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) (d.planeAvg_sum o₁)
  rw [add_comm,← sub_le_iff_le_add,div_eq_mul_one_div]
  refine hasSum_le (fun i => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ht
    (d.tail_mass.mul_right (1/2))
  exact (plane_projection (d.g o₁) (d.g (.inr i))).2.trans_le
    (pair_half _ (d.plane.norm_eq_one _) (d.plane.norm_eq_one _) (d.plane.2 (by simp)))

variable [Countable ι]

theorem mix_ratio (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hc : 0 < oscValue (A n F)) (hq : 0 < d.tailFourth / d.first^2) :
    4*√3*(π*oscValue (A n F))^3*(1+d.tailFourth/d.first^2)^4 ≤
      2*(1+(d.tailFourth/d.first^2)^2)^2 := by
  obtain ⟨M,hs,hp⟩ := d.avgSum ho
  have ht : HasSum (fun i : ι => d.a (.inr i)^2 * d.planeAvg (.inr i))
      (M - d.first^2 * d.planeAvg o₁) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) hs
  have hl := pow_pos d.first_pos 2
  have hq' : 0 < d.tailFourth := (div_pos_iff_of_pos_right hl).mp hq
  refine Smooth.mix_bound (w := fun i : ι => d.a (.inr i)^2)
    (b := fun i => d.planeAvg (.inr i)) (fun i => pow_pos (d.positive _) 2)
    (fun i => d.exact_planeAvg_pos hm hc _) hl (d.exact_planeAvg_pos hm hc o₁)
    (by positivity) d.tail_fourth_sum ht ?_ ?_ hq'
  · linarith only [hp,d.purity_split]
  intro i
  refine (d.exact_pair hm hc (i := o₁) (j := .inr i) (by simp)).trans ?_
  have hi := le_hasSum d.tail_mass i (fun _ _ => sq_nonneg _)
  change 1+d.first^2+d.a (.inr i)^2 ≤ 2
  linarith only [hi]

/-- The statement uses a strict buffer below the limiting Gaussian coefficient.
It therefore applies eventually even in the case of equality of the two constants. -/
theorem concentration (hm : Maximizer J (A n) F) (ho : OptimalPlane F)
    (hc : 0 < oscValue (A n F))
    (hk : 1391/2000 < 4*√3*(π*oscValue (A n F))^3) :
    543/1000 < d.first^2 ∧ d.tailFourth/d.first^2 < 83/200 ∧ 29/40 < d.X o₁ o₁ := by
  have h := d.compact_coefficient hm ho
  have hl := pow_pos d.first_pos 2
  have hr := div_le_div_of_nonneg_right d.tailFourth_le hl.le
  have hq : 0 ≤ d.tailFourth := Real.sqrt_nonneg _
  have ha := d.exact_planeAvg_pos hm hc o₁
  refine ⟨by linarith only [hk,h],
    (Smooth.schmidt_mass_ratio hl hr (by linarith only [hk]) h (d.mix_ratio hm ho hc)).2,?_⟩
  refine Smooth.schmidt_overlap_gap hl d.first_sq_le (div_nonneg hq hl.le) hr
    (div_pos ha hl) (by linarith only [hk]) h ?_ ?_ ?_ (d.mix_ratio hm ho hc)
  · have he := d.exact_single hm hc o₁
    change 4*√3*(π*oscValue (A n F))^3*d.first^4 ≤ ((1+2*d.first^2)/3)*(d.planeAvg o₁)^2 at he
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [he]
  · rw [show (1-d.first^2)/(2*d.first^2) = ((1-d.first^2)/2)/d.first^2 by field_simp]
    rw [← sub_le_iff_le_add, show d.planeAvg o₁ / d.first^2 - (1-d.first^2)/2/d.first^2 =
      (d.planeAvg o₁ - (1-d.first^2)/2)/d.first^2 by rw [← sub_div],div_le_iff₀ hl]
    linarith only [d.planeAvg_linear]
  · have he := d.planeAvg_sq_le ho o₁
    rw [d.purity_split] at he
    rw [div_pow,div_pow,show 1+d.tailFourth^2/(d.first^2)^2 = ((d.first^2)^2+d.tailFourth^2)/(d.first^2)^2 by rw [add_div,div_self (by positivity)],← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (sq_nonneg _)
end Decomposition

end Strichartz.Free
