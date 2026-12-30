module

public import Strichartz.MedEngine
import all Strichartz.MedEngine
public import Strichartz.MedSwap
import all Strichartz.MedSwap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Cache identities for the bounded integer calculation. -/
namespace Strichartz.Med
open Finset

theorem cache_eq {α : Type} (n : ℕ) (f : ℕ → α) : (cache n f).get = f := by
  funext i
  unfold cache
  dsimp only
  split
  · rw [Vector.getElem_ofFn]
  · rfl

theorem store_eq (n : ℕ) (f : Mat) : (store n f).get = f := by
  funext i
  simp only [store,cache_eq]

theorem sumI_eq (n : ℕ) (f : ℕ → ℤ) : sumI n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sum_range_succ,← ih,sumI,Nat.fold_succ]; rfl

end Strichartz.Med
