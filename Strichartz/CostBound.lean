module

public import Strichartz.CostTerm
import all Strichartz.CostTerm
public import Strichartz.CostCheck
import all Strichartz.CostCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The finite inequality on the 100 block masses. The only inputs to
`Data.bound` are nonnegativity and unit total mass. -/
noncomputable section
namespace Strichartz.Cost

variable (p : ℕ → ℝ)

theorem add_terms {α : Type} (s : List α) (good : α → Bool)
    (term : α → ℝ) (pairs : α → Grid) (lin : α → Bag)
    (bound : ∀ t, good t = true → 172/1000*(Q:ℝ)*term t ≤
      cost p (pairs t) + val p (lin t)) (hg : s.all good = true) :
    172/1000*(Q:ℝ)*(s.map term).sum ≤ cost p (s.flatMap pairs) + val p (s.flatMap lin) := by
  induction s with
  | nil => simp [cost,val,read]
  | cons t s ih =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.flatMap_cons,cost_append,val_append]
    linarith only [bound t hg.1,ih hg.2]

def Book.cubic (s : Book) (p : ℕ → ℝ) :=
  (s.bids.map (Bid.term p)).sum + (s.tails.map (Tail.term p)).sum

theorem Book.bound (hp : ∀ i, 0 ≤ p i) (hu : val p unit = 1) (s : Book) (h : s.ok = true) :
    val p s.coeff / Q + 172/1000*s.cubic p ≤ 4459/10000 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,ht⟩,hd⟩,hc⟩,he⟩ := h
  have hm := compare p hp _ _ hd hc he
  rw [debit,credit,cost_symm,cost_symm,cost_append,cost_append,cost_stretch,
    cost_single,val_scale,hu] at hm
  have hpay : cost p s.pay ≤ 4459/10000*(Q:ℝ) := by
    norm_num [Q] at hm ⊢
    linarith only [hm,cost_squares p s.squares]
  have h₁ := add_terms p _ _ _ _ _ (Bid.bound p hp) hb
  have h₂ := add_terms p _ _ _ _ _ (Tail.bound p hp) ht
  rw [pay,lin,cost_append,cost_append,cost_single,hu,mul_one,val_append,val_append] at hpay
  rw [cubic,← le_sub_iff_add_le,div_le_iff₀ qpos]
  linarith only [hpay,h₁,h₂]

namespace Data

def second (p : ℕ → ℝ) := val p coeff / Q + 857372769/10000000000*(p 1+2*p 3)
def third (p : ℕ → ℝ) := book.cubic p

theorem bound (hp : ∀ i, 0 ≤ p i) (hu : val p unit = 1) :
    second p + 172/1000 * third p ≤ 4459/10000 + 857372769/10000000000*(p 1+2*p 3) := by
  have h : val p coeff / Q + 172/1000 * third p ≤ 4459/10000 := Book.bound p hp hu book verified
  unfold second
  linarith only [h]

end Data
end Strichartz.Cost
