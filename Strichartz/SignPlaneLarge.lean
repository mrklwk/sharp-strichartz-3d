module

public import Strichartz.SignPlaneAtoms
import all Strichartz.SignPlaneAtoms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The large blocks have explicit positive Schur multipliers.
Only the last eleven distances from the upper corner require
corrections to the constant estimate. -/
noncomputable section
open Finset Real
namespace Strichartz.Projection.Schur

theorem m_pos : 0 < m := by norm_num [m]
theorem s_pos : 0 < s := by norm_num [s]

theorem delta_ge (i l : ℕ) : R ≤ delta i l := by
  unfold delta dy R
  split <;> norm_num

theorem atom_one (k : ℕ) (h : k ≤ 1) : atom y 1 k ≤ 1-y := by
  interval_cases k <;> norm_num [y,atom]

theorem slack (i l : ℕ) :
    R - s*(1-y) ≤ delta i l - s * entry y l i i := by
  by_cases he : i+l = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp he
    norm_num [R,s,y,delta,dy,entry,atom]
  · have h := entry_max (by norm_num [y] : 0 ≤ y) (by norm_num [y] : y ≤ 1)
      (show 1 ≤ i+l by omega) atom_one i
    exact sub_le_sub (delta_ge i l) (mul_le_mul_of_nonneg_left h s_pos.le)

theorem slack_pos (i l : ℕ) : 0 < delta i l - s * entry y l i i :=
  lt_of_lt_of_le (by norm_num [R,s,y]) (slack i l)

theorem charge_ge (i l : ℕ) : delta i l - s*entry y l i i ≤ charge i l :=
  le_mul_of_one_le_left (slack_pos i l).le (by unfold twice;split <;> norm_num)

theorem charge_pos (i l : ℕ) : 0 < charge i l :=
  (slack_pos i l).trans_le (charge_ge i l)

def ratio (n l j : ℕ) := b (n-j) / charge j l

theorem ratio_tail {n j : ℕ} (hj : 11 ≤ n-j) (l : ℕ) :
    ratio n l j ≤ 1/2 := by
  unfold ratio
  rw [div_le_iff₀ (charge_pos j l)]
  have hb : b 11 ≤ 1/2 * (R - s * (1-y)) := by
    rw [weight_eq]
    norm_num [Free.Gauss.Line.weight,R,s,y]
  exact (b_anti hj).trans (hb.trans (mul_le_mul_of_nonneg_left
    ((slack j l).trans (charge_ge j l)) (by norm_num)))

theorem entry_q (l i j : ℕ) : 0 ≤ entry q l i j :=
  entry_nn (by norm_num [q]) (by norm_num [q]) l i j

theorem over_nn (j : ℕ) : 0 ≤ over j := by unfold over; positivity

theorem large_term {n l : ℕ} (hn : 17 ≤ n+l) (i j : ℕ) :
    entry q l i j * ratio n l j ≤
      1/2 * entry q l i j + (if n-j < 11 then cost (n-j) else 0) := by
  by_cases hk : n-j < 11
  · rw [if_pos hk]
    obtain ⟨h₁,h₂⟩ := entry_peaks (by omega : n-j ≤ 10)
      (show 17-(n-j) ≤ j+l by omega) i
    have h : ratio n l j ≤ 1/2 + over (n-j) := by
      rw [ratio,div_le_iff₀ (charge_pos j l)]
      refine (ratio_bound (k := n-j) (by omega)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (add_nonneg (by norm_num) (over_nn _))
      exact (sub_le_sub (delta_ge j l) (mul_le_mul_of_nonneg_left h₂ s_pos.le)).trans (charge_ge j l)
    refine (mul_le_mul_of_nonneg_left h (entry_q _ _ _)).trans ?_
    rw [mul_add,mul_comm _ (1/2:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (over_nn _))
  · rw [if_neg hk,add_zero,mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (ratio_tail (by omega) l) (entry_q _ _ _)

theorem large_sum (n : ℕ) :
    (∑ j ∈ range (n+1), if n-j < 11 then cost (n-j) else 0) ≤
        ∑ k ∈ range 11, cost k := by
  have h := sum_range_reflect (fun k => if k < 11 then cost k else 0) (n+1)
  rw [Nat.add_sub_cancel] at h
  rw [h,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ _
    exact mul_nonneg (by positivity) (over_nn i)

theorem high {n l : ℕ} (hn : 17 ≤ n+l) : Witness n l (ratio n l) := by
  intro i _
  refine ⟨div_pos (b_pos _) (charge_pos i l),?_⟩
  have hr := sum_le_sum (s := range (n+1)) (fun j _ => large_term hn i j)
  rw [sum_add_distrib,← mul_sum] at hr
  have h := hr.trans (add_le_add (mul_le_mul_of_nonneg_left
    (row_bound (by norm_num [q] : 0 ≤ q) (by norm_num [q]) l i n)
    (by norm_num)) (large_sum n))
  have hh := (mul_le_mul_of_nonneg_left h m_pos.le).trans excess_total
  rw [show charge i l * ratio n l i = b (n-i) from mul_div_cancel₀ _ (charge_pos i l).ne',
      mul_comm m,mul_assoc]
  exact mul_le_of_le_one_right (b_pos _).le hh

theorem witness_exists {n l : ℕ} (hn : 0 < n+l) : ∃ v, Witness n l v := by
  rcases le_or_gt (n+l) 16 with h|h
  · exact ⟨_,small hn h⟩
  · exact ⟨_,high h⟩

end Strichartz.Projection.Schur
