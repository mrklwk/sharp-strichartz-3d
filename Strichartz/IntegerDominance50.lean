module

public import Strichartz.DiagonalDominance50
import all Strichartz.DiagonalDominance50

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.Local50
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integer_weighted_dominance (G : I → I → ℤ) (t : I → ℕ)
    (ht : ∀ i, 0<t i) (hs : ∀ i j, G i j=G j i)
    (hd : ∀ i, (∑ j, if i=j then 0 else |G i j| * (t j:ℤ)) ≤ G i i*(t i:ℤ))
    (x : I → ℝ) :
    0 ≤ Strichartz.Resolvent32.form (fun i j => (G i j:ℝ)) x x := by
  apply weighted_dominance (fun i j => (G i j:ℝ)) (fun i => (t i:ℝ))
  · intro i; exact_mod_cast ht i
  · intro i j; exact_mod_cast hs i j
  · intro i; exact_mod_cast hd i

#print axioms integer_weighted_dominance
end Strichartz.Local50
