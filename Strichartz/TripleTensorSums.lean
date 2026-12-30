module

public import Strichartz.TripleTensorDefs
import all Strichartz.TripleTensorDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reindex the degree shells as a simplex, then keep the inscribed box.
Only the weight, not the approximant, is truncated. -/
open Finset
namespace Strichartz.TripleBlock

private theorem diagonal_sum (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ range (n+1), ∑ i ∈ range (t+1), F i (t-i)) =
    ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), F i j := by
  rw [sum_comm' (t' := range (n+1)) (s' := fun i => Ico i (n+1))
    (by simp only [mem_range,mem_Ico]; intros; omega)]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [sum_Ico_eq_sum_range,show n+1-i = n-i+1 by omega]
  simp only [Nat.add_sub_cancel_left]

theorem shells_eq (K : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ range (K+1), ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), F a b (n-a-b)) =
    ∑ a ∈ range (K+1), ∑ b ∈ range (K-a+1), ∑ c ∈ range (K-a-b+1), F a b c := by
  rw [diagonal_sum K (fun a t => ∑ b ∈ range (t+1), F a b (t-b))]
  exact sum_congr rfl fun a _ => diagonal_sum _ (F a)

private theorem enlarge {N M : ℕ} {F G : ℕ → ℝ} (h : N ≤ M)
    (hG : ∀ i, 0 ≤ G i) (hFG : ∀ i, i < N → F i ≤ G i) :
    ∑ i ∈ range N, F i ≤ ∑ i ∈ range M, G i :=
  (sum_le_sum fun i hi => hFG i (mem_range.mp hi)).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => hG i)

theorem box_le_shells (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (hF : ∀ a b c, 0 ≤ F a b c) :
    (∑ a ∈ range (N+1), ∑ b ∈ range (N+1), ∑ c ∈ range (N+1), F a b c) ≤
      ∑ n ∈ range (3*N+1), ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), F a b (n-a-b) := by
  rw [shells_eq]
  refine enlarge (by omega) (fun a => sum_nonneg fun b _ => sum_nonneg fun c _ => hF a b c)
    fun a ha => ?_
  refine enlarge (by omega) (fun b => sum_nonneg fun c _ => hF a b c) fun b hb => ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun c _ _ => hF a b c

end Strichartz.TripleBlock
