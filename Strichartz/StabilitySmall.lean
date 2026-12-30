module

public import Strichartz.StabilitySix
import all Strichartz.StabilitySix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Low-degree entries of the binomial spectrum (24). Exact rational
arithmetic is reduced by the kernel. -/
noncomputable section
namespace Strichartz.Free.Stability

/-- Formula (24), with n = a+b and b ≤ a. -/
def slotEntry (k n b : ℕ) : ℚ :=
  (-1/(k:ℚ))^n * ∑ j ∈ Finset.range (b+1),
    (((n-b).choose j : ℚ) * (b.choose j : ℚ) * (1-(k:ℚ)^2)^j / ((k-2+j).choose j : ℚ))

def slotLimit (k : ℕ) : ℚ := (2*(k:ℚ)+1)/(k:ℚ)^3

set_option maxHeartbeats 1500000 in
theorem slot_small_two : ∀ n : Fin 10, ∀ b : Fin 5,
    0 < b.val → 2*b.val ≤ n.val → slotEntry 2 n.val b.val ≤ slotLimit 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem slot_small_three : ∀ n : Fin 7, ∀ b : Fin 4,
    0 < b.val → 2*b.val ≤ n.val → slotEntry 3 n.val b.val ≤ slotLimit 3 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem slot_small_four : ∀ n : Fin 6, ∀ b : Fin 3,
    0 < b.val → 2*b.val ≤ n.val → slotEntry 4 n.val b.val ≤ slotLimit 4 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem slot_small_five : ∀ n : Fin 6, ∀ b : Fin 3,
    0 < b.val → 2*b.val ≤ n.val → slotEntry 5 n.val b.val ≤ slotLimit 5 := by
  decide +kernel

end Strichartz.Free.Stability
