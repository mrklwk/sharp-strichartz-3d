module

public import Strichartz.PacketGainFour
import all Strichartz.PacketGainFour
public import Strichartz.PacketExpand
import all Strichartz.PacketExpand

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Quadratic bound keeping the two low-degree traces separate -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Tensor
open Spectrum

set_option maxHeartbeats 600000 in
theorem integral_seven : I 7 = 3/5 * (394304/1000000:ℝ) := by
  have h₂ := cosMoment_step 0
  have h₃ := cosMoment_step 1
  have h₄ := cosMoment_step 2
  have h₅ := cosMoment_step 3
  have h₆ := cosMoment_step 4
  have h₇ := cosMoment_step 5
  norm_num [I_sum,Finset.sum_range_succ,term,bin,h₇,h₆,h₅,h₄,h₃,h₂,cosMoment_one,cosMoment_zero]

variable (S : Finset R3) (a : R3 → ℝ)

theorem gain_higher (n : ℕ) (hn : 6 ≤ n) :
    total S a n ≤ 394304/1000000 * G S a n := by
  have h : 3/5 * total S a n ≤ 3/5 * (394304/1000000 * G S a n) := by
    rw [total,mul_sum,← mul_assoc,← integral_seven]
    calc
      _ ≤ ∑ j ∈ range (n/2+1), term (n+1) (2*j) * G S a n := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        have ht := compare_term S a (n-2*j) j
        rw [Nat.sub_add_cancel (by omega : 2*j ≤ n)] at ht
        exact ht
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((even_sum n).trans (I_anti (by omega))) (G_nonneg S a n)
  exact le_of_mul_le_mul_left h (by norm_num)

theorem gain_at_four :
    total S a 4 ≤ 394304/1000000 * G S a 4 + 61696/1000000 * (M S a 0 2/960) := by
  have hm := compare S a (angular 0) 1
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial] at hm ⊢
  linarith only [hm, gain_four S a, M_nonneg S a 4 0]

theorem gain_at_five :
    total S a 5 ≤ 394304/1000000 * G S a 5 := by
  have hm := compare S a third 1
  norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial] at hm ⊢
  linarith only [hm, gain_five S a, M_nonneg S a 5 0]

set_option maxHeartbeats 600000 in
theorem gain_degree (h : Cancel S a) (n : ℕ) :
    total S a n ≤ 394304/1000000 * G S a n + 61696/1000000 *
      ((if n = 3 then M S a 1 1/80 else 0) + (if n = 4 then M S a 0 2/960 else 0)) := by
  by_cases hn : 6 ≤ n
  · simpa only [if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), add_zero, mul_zero]
      using gain_higher S a n hn
  by_cases h5 : n = 5
  · subst n
    simpa using gain_at_five S a
  by_cases h4 : n = 4
  · subst n
    simpa using gain_at_four S a
  have hz : M S a 0 0 = 0 := by simp [M_zero,h.zero]
  have hr : M S a 0 1 = 0 := by simp [M_zero,h.radial]
  have hf := M_first S a h
  have he := compare S a third 0
  have hn' : n ≤ 3 := by omega
  interval_cases n <;>
    norm_num [total,W,G,w,g,sum_range_succ,Nat.factorial,hz,hr,hf]
  all_goals linarith only [he, M_nonneg S a 2 0, M_nonneg S a 3 0]

theorem gain_sum (h : Cancel S a) :
    secondValue S a ≤ 394304/1000000 * gramValue S a +
      61696/1000000 * (M S a 1 1/80 + M S a 0 2/960) := by
  have hm := (hasSum_ite_eq (3:ℕ) (M S a 1 1/80)).add (hasSum_ite_eq (4:ℕ) (M S a 0 2/960))
  exact hasSum_le (gain_degree S a h) (second_sum S a)
    (((gram_sum S a).mul_left _).add (hm.mul_left _))

end Strichartz.Free.Gauss.Tensor
