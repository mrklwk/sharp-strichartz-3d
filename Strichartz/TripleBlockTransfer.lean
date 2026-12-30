module

public import Strichartz.TripleBlockPoly
import all Strichartz.TripleBlockPoly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The reciprocal weight estimate on polynomial coefficients, in the
form used for weighted Cauchy–Schwarz. -/
open Finset
namespace Strichartz.TripleBlock
noncomputable section

def reciprocal (a b c : ℕ) : ℝ :=
  if forbidden a b c then 0 else 1 / (1 - (d a b c : ℝ))

theorem reciprocal_eq {a b c : ℕ} (ha : a < 19) (hb : b < 19) (hc : c < 19) :
    reciprocal a b c = 1 - (q a b c : ℝ) := by
  unfold reciprocal q
  split
  · simp
  · have he : (d a b c : ℝ) < 1 := by exact_mod_cast (validD ha hb hc).2.2
    push_cast
    have hd := sub_pos.mpr he
    field_simp
    ring

def mass (p : P₃) (a b c : ℕ) : ℝ :=
  ↑(a.factorial * b.factorial * c.factorial) * ‖entry p a b c‖^2

theorem low_reciprocal (n : ℕ) (h₀ : 3 ≤ n) (h₁ : n < 19) (z : Col n → ℂ) :
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      reciprocal a b (n-a-b) * mass (poly n z) a b (n-a-b) ≤
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), mass (poly n z) a b (n-a-b) := by
  rw [← sub_nonneg,← sum_sub_distrib]
  refine (low n h₀ h₁ z).trans_eq ?_
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  simp at ha hb
  dsimp only [mass]
  rw [reciprocal_eq (by omega) (by omega) (by omega)]
  ring

end
end Strichartz.TripleBlock
