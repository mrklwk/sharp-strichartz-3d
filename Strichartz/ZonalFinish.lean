module

public import Strichartz.ZonalGroups
import all Strichartz.ZonalGroups
public import Strichartz.ZonalLow
import all Strichartz.ZonalLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Joining the uniform tail estimate to the remaining finite inequalities. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.PolynomialTest
open Zonal Tensor

theorem tail_estimate (S : Finset R3) (z : R3 → ℂ) (N : ℕ)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < mass S z N) :
    |cubic S z N - cubic S z (min N 27)| ≤
      √(mass S z N) * mass S z N * (Cost.Data.tails.map (Cost.Tail.term (shares S z N))).sum := by
  rw [split_rows S z N,add_sub_cancel_left]
  exact tail_list S z N hr hi hm

theorem all_cutoffs (h : LowTests) (S : Finset R3) (z : R3 → ℂ) (N : ℕ)
    (hn : 5 ≤ N) (hr : Cancel S (fun x => (z x).re))
    (hi : Cancel S (fun x => (z x).im)) (hm : 0 < mass S z N) :
    CubicBound S z N := by
  have he : |cubic S z N| ≤ |cubic S z (min N 27)| + |cubic S z N - cubic S z (min N 27)| := by
    have h' := abs_add_le (cubic S z (min N 27)) (cubic S z N - cubic S z (min N 27))
    rwa [add_comm (cubic S z (min N 27)),sub_add_cancel] at h'
  have h' := he.trans (add_le_add (low_estimate h S z N hn hr hi hm)
    (tail_estimate S z N hr hi hm))
  rw [← mul_add] at h'
  exact h'

theorem tests_of_low (h : LowTests) : Tests := by
  apply cubic_tests
  intro S z N hn hr hi _ hm
  exact all_cutoffs h S z N hn hr hi (lt_trans (by norm_num) hm.1)

end Strichartz.Free.Gauss.PolynomialTest
