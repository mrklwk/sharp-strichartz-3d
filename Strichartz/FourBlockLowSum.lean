module

public import Strichartz.FourBlockLow
import all Strichartz.FourBlockLow
public import Strichartz.BasisAngular
import all Strichartz.BasisAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Summing estimates that discard the first three total degrees. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Four
open Finset

theorem sum_by_degree {f : Index → ℝ} {g : ℕ → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B) (hn : ∀ i, 0 ≤ f i)
    (h : ∀ n : ℕ, g n ≤ ∑ b ∈ range (n+3+1), f (n+3-b,b)) : B ≤ A := by
  have hs : HasSum (fun n : ℕ => ∑ b ∈ range (n+1), f (n-b,b)) A := by
    apply (Gauss.Signed.Angular.cart.hasSum_iff.mpr hf).sigma
    intro n
    rw [← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  exact hasSum_le_inj (fun n : ℕ => n+3) (fun _ _ he => Nat.add_right_cancel he)
    (fun _ _ => sum_nonneg fun _ _ => hn _) h hg hs

end Strichartz.Free.Stability.Hermite.Four
