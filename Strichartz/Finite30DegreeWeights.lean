module

public import Strichartz.Finite30Fast
import all Strichartz.Finite30Fast

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30
open Free.Stability.Hermite

/-- Lower affine endpoint values, with the diagonal correction subtracted. -/
def DegreeLowers (r : Row) (L H : ℕ → ℤ) : Prop :=
  ∀ i j : ℕ, valid i j →
    L (i+j) ≤ (line r.l r.lo).1 * (r.read (i,j)).1 - (r.read (i,j)).2 ∧
    H (i+j) ≤ (line r.l r.hi).1 * (r.read (i,j)).1 - (r.read (i,j)).2

def degreeCost (r : Row) (L H : ℕ → ℤ) (n s : ℕ) : ℤ :=
  min (L s + L (n-s) + (line r.l r.lo).2)
      (H s + H (n-s) + (line r.l r.hi).2) + r.diag

theorem degreeCost_le (r : Row) (L H : ℕ → ℤ) (h : DegreeLowers r L H)
    (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b)
    (hv : valid i j) (hv' : valid (a-i) (b-j)) :
    degreeCost r L H (a+b) (i+j) ≤ rowCost r a b i j := by
  have he : ¬(i=0 ∧ j=0 ∨ i=a ∧ j=b) := by
    intro hh
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [valid] at hv hv'
  have hn : (a-i)+(b-j) = a+b-(i+j) := by omega
  have h₁ := h i j hv
  have h₂ := h (a-i) (b-j) hv'
  rw [hn] at h₂
  rw [rowCost,if_neg he,if_pos ⟨hv,hv'⟩]
  have hL : L (i+j)+L (a+b-(i+j))+(line r.l r.lo).2+r.diag ≤
      val (line r.l r.lo) ((r.read (i,j)).1+(r.read (a-i,b-j)).1) -
        (r.read (i,j)).2-(r.read (a-i,b-j)).2+r.diag := by
    unfold val
    push_cast
    nlinarith only [h₁.1,h₂.1]
  have hH : H (i+j)+H (a+b-(i+j))+(line r.l r.hi).2+r.diag ≤
      val (line r.l r.hi) ((r.read (i,j)).1+(r.read (a-i,b-j)).1) -
        (r.read (i,j)).2-(r.read (a-i,b-j)).2+r.diag := by
    unfold val
    push_cast
    nlinarith only [h₁.2,h₂.2]
  have hm := min_le_min hL hH
  simpa only [degreeCost,wInt,min_add_add_right,min_sub_sub_right] using hm

end Strichartz.Med.Finite30
