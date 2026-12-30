module

public import Strichartz.EvenMultiplierLow
import all Strichartz.EvenMultiplierLow
public import Strichartz.EvenMultiplierTail
import all Strichartz.EvenMultiplierTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! All-degree diagonal bounds for the even part of the multiplier. -/
noncomputable section
namespace Strichartz.Schmidt.Replace
open Free.Gauss.Line.Fock.Basis

theorem even_diagonal_required (n : ℕ) (he : Even n) (hn : 1 ≤ n) :
    (polynomialMatrix evenPolynomial n n).re ≤ (271/1000:ℝ) := by
  by_cases h8 : 8 ≤ n
  · linarith only [even_diagonal_tail n h8]
  have h : n=2 ∨ n=4 ∨ n=6 := by obtain ⟨k,hk⟩ := he; omega
  rcases h with rfl|rfl|rfl
  · exact even_diagonal_2
  · linarith only [even_diagonal_4]
  · linarith only [even_diagonal_6]

theorem even_diagonal_high_required (n : ℕ) (he : Even n) (hn : 3 ≤ n) :
    (polynomialMatrix evenPolynomial n n).re ≤ (201/1000:ℝ) := by
  by_cases h8 : 8 ≤ n
  · exact even_diagonal_tail n h8
  have h : n=4 ∨ n=6 := by obtain ⟨k,hk⟩ := he; omega
  rcases h with rfl|rfl
  · exact even_diagonal_4
  · exact even_diagonal_6

end Strichartz.Schmidt.Replace
