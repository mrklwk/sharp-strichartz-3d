module

public import Strichartz.LinearVersion
import all Strichartz.LinearVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Product coordinates and subtraction for the free evolution -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

def plain (v : R3) : Lens.Space := (v.ofLp.1.ofLp,v.ofLp.2)

theorem U_sub (f k : H) :
    U (f-k) =ᵐ[volume] fun z => U f z - U k z := by
  have h := linear_U 1 (-1) f k
  rw [one_smul,neg_one_smul,← sub_eq_add_neg] at h
  filter_upwards [h] with z hz
  rw [hz]
  erw [one_smul ℝ (U f z), neg_one_smul ℝ (U k z), sub_eq_add_neg]

end Strichartz.Free
