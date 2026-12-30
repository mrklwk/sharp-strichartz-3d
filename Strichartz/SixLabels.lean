module

public import Strichartz.SixLabelsBase
import all Strichartz.SixLabelsBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The slot action against earlier degrees implies the form estimate
on the whole closed slot subspace, by self-adjointness of the swap. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2 Labels

theorem triangular_of_action {n : ℕ} (h : SlotAction n) :
    Triangular (tests n) (stack n).exchange (value n) := by
  intro m x hx ho
  rw [tests_hull] at hx
  rintro y ⟨a,b,rfl,c,rfl⟩
  rw [value_index]
  apply h a b c x hx
  intro i j hij d
  exact ho (index i j) (index_lt hij) _ ⟨i,j,rfl,d,rfl⟩

theorem limit_of_action {n : ℕ} (hn : n ≤ 3) (h : SlotAction n) :
    (stack n).Limit (n+2) := by
  intro w hw
  rw [← tests_hull] at hw
  have he := form_bound _ _ _ (triangular_of_action h) (stack n).symmetry (value_bound hn) hw
  rw [tests_zero] at he
  exact he

theorem limits_of_action (h : ∀ n : ℕ, n ≤ 3 → SlotAction n) : Limits :=
  fun n hn => limit_of_action hn (h n hn)

end Strichartz.Free.Stability.Six
