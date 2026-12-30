module

public import Strichartz.LeaderRowPlane
import all Strichartz.LeaderRowPlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # All three estimates for the mixed plane and the full leading-weight proposition -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate Classical
namespace Strichartz.Free.Decomposition
open Lens Variational SmoothMax
variable {F : H} {ι : Type} (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem X_diagonal {i j : Unit ⊕ ι} (h : i ≠ j) :
    2*d.X i j ≤ d.X j j + 1/2 := by
  have hi : d.X i j = ‖pairProj (Collision.generators Plane₂) (d.g i) (d.g j)‖^2 :=
    (plane_projection _ _).2
  have hj : d.X j j = ‖pairProj (Collision.generators Plane₂) (d.g j) (d.g j)‖^2 :=
    (plane_projection _ _).2
  rw [hi,hj]
  exact Row.pair_diagonal (d.line.norm_eq_one i) (d.plane.norm_eq_one i) (d.plane.norm_eq_one j)
    (d.plane.2 h.symm)

theorem planeAvg_two (i : ι) : d.X o₁ (.inr i) +
    d.a (.inr i)^2 / d.first^2 * d.X (.inr i) (.inr i) ≤ d.planeAvg (.inr i) / d.first^2 := by
  have hh := sum_le_hasSum ({o₁, .inr i} : Finset (Unit ⊕ ι))
    (fun j _ => mul_nonneg (sq_nonneg _) (d.X_nonneg _ _)) (d.planeAvg_sum (.inr i))
  rw [Finset.sum_pair (by simp),d.X_symm (.inr i) o₁] at hh
  have hf := d.first_pos
  apply (le_div_iff₀ (pow_pos hf 2)).mpr
  rw [add_mul,mul_right_comm (d.a _ ^2 / _),div_mul_cancel₀ _ (pow_pos hf 2).ne',mul_comm]
  exact hh

variable [Nonempty ι]

theorem mean_tail :
    HasSum (fun i : ι => d.a (.inr i)^2 / d.first^2 * d.X o₁ (.inr i))
      (d.t^2*d.mixedPlane) := by
  have hs : HasSum (fun i : ι => d.a (.inr i)^2 * d.X o₁ (.inr i))
      (d.planeAvg o₁ - d.first^2 * d.headPlane) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) (d.planeAvg_sum o₁)
  have ht : 0 < d.t^2 := pow_pos (div_pos d.tail_pos d.first_pos) _
  have hf := d.first_pos
  have he : d.t^2*d.mixedPlane = (d.planeAvg o₁-d.first^2*d.headPlane)/d.first^2 := by
    rw [mixedPlane,mul_div_cancel₀ _ ht.ne',headRatio]
    field_simp
  rw [he]
  refine (hs.div_const (d.first^2)).congr_fun fun i => ?_
  rw [div_mul_eq_mul_div]

variable [Countable ι]

theorem mixed_complete (h : LateMaximum n F) :
    d.mixedPlane ≤ min (1/2) (min ((1-d.headPlane + 3/2*d.t^4)/(2*d.t^2*(1+d.t^2)))
      (7*(1-d.headPlane)/(9*d.t^2))) := by
  obtain ⟨T,H⟩ := d.normalized_tests h.1 h.2.1 h.2.2.1 h.2.2.2.1
  apply H.toPair.x_min (T := T-d.t^2*d.mixedPlane) _ _ d.mixedPlane_half
  · linarith only [H.purity,H.toPair.balance]
  have hm := d.mean_tail
  have hs := (hm.add (H.squares.mul_left (1/2 : ℝ))).sub
    (((H.mass.mul_left (1/2 : ℝ)).sub hm).mul_left (2*d.t^2))
  suffices he : d.t^2*d.mixedPlane + 1/2*d.fourthRatio^2 -
      2*d.t^2*(1/2*d.t^2-d.t^2*d.mixedPlane) ≤ T by linarith only [he]
  refine hasSum_le (fun i => ?_) hs H.mixed
  have hu : d.X o₁ (.inr i) ≤ 1/2 := (plane_projection (d.g o₁) (d.g (.inr i))).2.trans_le
    (pair_half _ (d.plane.norm_eq_one _) (d.plane.norm_eq_one _) (d.plane.2 (by simp)))
  let m := d.a (.inr i)^2 / d.first^2
  have h₁ : 0 ≤ (d.t^2-m)*m*(1/2-d.X o₁ (.inr i)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (H.m_le_t_sq i)) (H.m_pos i).le) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left (d.X_diagonal (i:=o₁) (j:=.inr i) (by simp)) (sq_nonneg m)
  have h₃ := mul_le_mul_of_nonneg_left (d.planeAvg_two i) (H.m_pos i).le
  unfold m at h₁ h₂
  linarith only [h₁,h₂,h₃]

theorem proposition_six (h : LateMaximum n F) :
    19/25 < d.first^2 ∧ d.t < 281/500 ∧
      d.mixedPlane ≤ min (1/2) (min ((1-d.headPlane + 3/2*d.t^4)/(2*d.t^2*(1+d.t^2)))
        (7*(1-d.headPlane)/(9*d.t^2))) :=
  ⟨(d.leader h).1,(d.leader h).2,d.mixed_complete h⟩

end Strichartz.Free.Decomposition
