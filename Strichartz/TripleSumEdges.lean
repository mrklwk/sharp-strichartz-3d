module

public import Strichartz.TripleSum
import all Strichartz.TripleSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The three rotated copies of the apex inequality. -/
open Finset
namespace Strichartz.TripleBlock
noncomputable section
variable {n : ℕ} {M : ℕ → ℕ → ℕ → ℝ}

theorem cap_nonneg (hn : 19 ≤ n)
    (h₂₃ : ∀ a b c, a+b+c = n → M a b c = M a c b)
    (he : 2/3 * M n 0 0 ≤ 2*M (n-1) 1 0 +
        (2*M (n-2) 2 0 + M (n-2) 1 1) +
        2*M (n-3) 2 1 + (2*M (n-4) 3 1 + M (n-4) 2 2)) :
    0 ≤ triangle n (cap n M) := by
  rw [triangle_truncate n (by omega) _ (by
    intro a b hab
    exact if_neg (not_le.mpr hab))]
  norm_num [triangle,sum_range_succ,cap,cost,bad]
  linarith only [he,h₂₃ (n-1) 1 0 (by omega),h₂₃ (n-2) 2 0 (by omega),
    h₂₃ (n-3) 2 1 (by omega),h₂₃ (n-4) 3 1 (by omega)]

theorem cap_point (hn : 19 ≤ n)
    (hM : ∀ a b c, a+b+c = n → 0 ≤ M a b c)
    (h₁₂ : ∀ a b c, a+b+c = n → M a b c = M b a c)
    (h₂₃ : ∀ a b c, a+b+c = n → M a b c = M a c b)
    (a b c : ℕ) (hs : a+b+c = n) :
    cap n M a b + cap n M b c + cap n M c a ≤ (q a b c : ℝ) * M a b c := by
  have hn' : 19 ≤ a+b+c := by omega
  have rot (i j k : ℕ) (h : i+j+k = n) : M i j k = M j k i :=
    (h₁₂ i j k h).trans (h₂₃ j i k (by omega))
  unfold cap
  by_cases hab : a+b ≤ 4
  · rw [if_pos hab,if_neg (by omega : ¬ b+c ≤ 4),if_neg (by omega : ¬ c+a ≤ 4),
      add_zero,add_zero,cost_eq hn' hab,show n-(a+b) = c by omega,rot c a b (by omega)]
  by_cases hbc : b+c ≤ 4
  · rw [if_neg hab,if_pos hbc,if_neg (by omega : ¬ c+a ≤ 4),zero_add,add_zero,
      cost_eq (c:=a) (by omega) hbc,show n-(b+c) = a by omega,cost_cycle hn']
  by_cases hca : c+a ≤ 4
  · rw [if_neg hab,if_neg hbc,if_pos hca,zero_add,zero_add,
      cost_eq (c:=b) (by omega) hca,show n-(c+a) = b by omega,← rot a b c hs,
      cost_cycle (a:=c) (b:=a) (c:=b) (by omega)]
  rw [if_neg hab,if_neg hbc,if_neg hca,zero_add,zero_add,q_high hn',
    if_neg (by omega : ¬(a+b = 0 ∨ b+c = 0 ∨ c+a = 0))]
  exact mul_nonneg (by split <;> norm_num) (hM a b c hs)

theorem high_sum (n : ℕ) (hn : 19 ≤ n) (M : ℕ → ℕ → ℕ → ℝ)
    (hM : ∀ a b c, a+b+c = n → 0 ≤ M a b c)
    (h₁₂ : ∀ a b c, a+b+c = n → M a b c = M b a c)
    (h₂₃ : ∀ a b c, a+b+c = n → M a b c = M a c b)
    (he : 2/3 * M n 0 0 ≤ 2*M (n-1) 1 0 +
        (2*M (n-2) 2 0 + M (n-2) 1 1) +
        2*M (n-3) 2 1 + (2*M (n-4) 3 1 + M (n-4) 2 2)) :
    0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      (q a b (n-a-b) : ℝ) * M a b (n-a-b) := by
  have h := cap_nonneg hn h₂₃ he
  have hc := h.trans_eq (triangle_cycle n (cap n M)).symm
  have hb := h.trans_eq (triangle_back n (cap n M)).symm
  refine (add_nonneg (add_nonneg h hc) hb).trans ?_
  unfold triangle
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun b hb' => ?_
  exact cap_point hn hM h₁₂ h₂₃ a b (n-a-b) (by simp at ha hb'; omega)

end
end Strichartz.TripleBlock
