module

public import Strichartz.TripleTensorBox
import all Strichartz.TripleTensorBox
public import Strichartz.TripleTensorSums
import all Strichartz.TripleTensorSums

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The unnormalized tensor-cube defect. This holds for arbitrary
sequences because the discarded part of each shell has nonnegative
charge. Only the first 3N+1 approximants affect the right hand side. -/
open Finset
namespace Strichartz.TripleBlock

theorem tensor_forbidden (f : ℕ → ℂ) (h₁ : f 1 = 0) (h₂ : f 2 = 0) (a b c : ℕ)
    (h : forbidden a b c) : f a * f b * f c = 0 := by
  simp only [forbidden,bad,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (((rfl|rfl)|(rfl|rfl))|(rfl|rfl)) <;> simp [h₁,h₂]

theorem tensor_shell (f : ℕ → ℂ) (h₁ : f 1 = 0) (h₂ : f 2 = 0)
    (p : ∀ n, Col n → ℂ) (n : ℕ) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), charge f a b (n-a-b)) ≤ defect f p n :=
  poly_gap n (p n) (fun a b c => f a * f b * f c)
    (fun a b c _ => tensor_forbidden f h₁ h₂ a b c)

theorem tensor_gap (N : ℕ) (f : ℕ → ℂ) (h₁ : f 1 = 0) (h₂ : f 2 = 0)
    (p : ∀ n, Col n → ℂ) :
    3*(‖f 0‖^2)^2*(2/5*tailU N f-tailZ N f) + 99/2*‖f 0‖^2*(tailZ N f)^2 ≤
      ∑ n ∈ range (3*N+1), defect f p n := by
  rw [← charge_box]
  exact (box_le_shells N (charge f) (charge_nonneg f)).trans
    (sum_le_sum fun n _ => tensor_shell f h₁ h₂ p n)

end Strichartz.TripleBlock
