module

public import Strichartz.TripleBlockGap
import all Strichartz.TripleBlockGap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Triangle sums and disjoint three-coordinate corner neighborhoods
for degrees at least nineteen. -/
open Finset
namespace Strichartz.TripleBlock
noncomputable section

def triangle (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), f a b

theorem triangle_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    triangle n (fun a b => f b a) = triangle n f := by
  unfold triangle
  rw [sum_comm' (t' := range (n+1)) (s' := fun b => range (n-b+1))
    (by simp only [mem_range]; intros; omega)]

theorem triangle_flip (n : ℕ) (f : ℕ → ℕ → ℝ) :
    triangle n (fun a b => f a (n-a-b)) = triangle n f := by
  apply sum_congr rfl
  intro a _
  simpa only [Nat.add_sub_cancel] using sum_range_reflect (f a) (n-a+1)

theorem triangle_cycle (n : ℕ) (f : ℕ → ℕ → ℝ) :
    triangle n (fun a b => f b (n-a-b)) = triangle n f := by
  refine Eq.trans ?_ ((triangle_swap n (fun a b => f a (n-a-b))).trans (triangle_flip n f))
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  dsimp only
  rw [show n-a-b = n-b-a by omega]

theorem triangle_back (n : ℕ) (f : ℕ → ℕ → ℝ) :
    triangle n (fun a b => f (n-a-b) a) = triangle n f :=
  (triangle_flip n (fun a b => f b a)).trans (triangle_swap n f)

theorem triangle_truncate (n : ℕ) (hn : 4 ≤ n) (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, 4 < a+b → f a b = 0) :
    triangle n f = triangle 4 f := by
  unfold triangle
  rw [← sum_subset (f:=fun a => ∑ b ∈ range (n-a+1), f a b)
    (range_mono (show 4+1 ≤ n+1 by omega)) (by
      intro a _ ha
      simp only [mem_range] at ha
      exact sum_eq_zero fun b _ => hf a b (by omega))]
  refine sum_congr rfl fun a ha => Eq.symm (sum_subset (range_mono (by omega)) ?_)
  intro b _ hb
  simp only [mem_range] at ha hb
  exact hf a b (by omega)

theorem x_high {i : ℕ} (hi : 10 ≤ i) : x i = 2/5 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk,add_comm]
  rfl

theorem pair_high {i j : ℕ} (h : 19 ≤ i+j) :
    pair i j = if i = 0 ∨ j = 0 then 2/5 else 0 := by
  by_cases hi : i = 0
  · simp [pair,hi,show j ≠ 0 by omega,x_high (show 10 ≤ j by omega)]
  by_cases hj : j = 0
  · simp [pair,hj,hi,x_high (show 10 ≤ i by omega)]
  by_cases h' : 10 ≤ i
  · simp [pair,hi,hj,x_high h']
  · simp [pair,hi,hj,x_high (show 10 ≤ j by omega)]

theorem q_high {a b c : ℕ} (h : 19 ≤ a+b+c) :
    (q a b c : ℝ) = if forbidden a b c then 1 else
      if a+b = 0 ∨ b+c = 0 ∨ c+a = 0 then -(2:ℝ)/3 else 0 := by
  have hd : d a b c =
      if a+b = 0 ∨ b+c = 0 ∨ c+a = 0 then 2/5 else 0 := by
    unfold d
    split
    · rw [pair_high (by omega)]
      split_ifs <;> first | rfl | omega
    split
    · rw [pair_high (by omega)]
      split_ifs <;> first | rfl | omega
    split
    · rw [pair_high (by omega)]
      split_ifs <;> first | rfl | omega
    · rw [if_neg (by omega)]
  rw [q,hd]
  split_ifs <;> norm_num

def cost (a b : ℕ) : ℝ :=
  if bad a || bad b then 1 else if a+b = 0 then -(2:ℝ)/3 else 0

def cap (n : ℕ) (M : ℕ → ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a+b ≤ 4 then cost a b * M (n-(a+b)) a b else 0

theorem cost_cycle {a b c : ℕ} (h : 19 ≤ a+b+c) :
    (q a b c : ℝ) = (q b c a : ℝ) := by
  rw [q_high h,q_high (by omega)]
  have hf : forbidden a b c = forbidden b c a := by
    simp only [forbidden,Bool.or_assoc,Bool.or_comm]
  rw [hf]
  split_ifs <;> first | rfl | omega

theorem cost_eq {a b c : ℕ} (h : 19 ≤ a+b+c) (hab : a+b ≤ 4) :
    cost a b = (q a b c : ℝ) := by
  have hc : bad c = false := by simp [bad,show c ≠ 1 by omega,show c ≠ 2 by omega]
  simp only [q_high h,cost,forbidden,hc,Bool.or_false]
  split_ifs <;> first | rfl | omega

end
end Strichartz.TripleBlock
