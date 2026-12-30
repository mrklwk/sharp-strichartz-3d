module

public import Strichartz.HermiteRows
import all Strichartz.HermiteRows

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The endpoint and interior inequalities needed for every large block.
Only the first seventeen pairs and the minimum of the remaining
weights in each row are used in the rational tests. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite

def line (l u : ℚ) (v : ℚ) := u*v - 29/200 * (1+u) * (1+u+2*l*u)

def Row.test (r : Row) (e : Entry) : Bool :=
  let v := (e.1:ℚ)/10^6 + (r.c:ℚ)/10^6
  let q := r.bound/27 + (e.2:ℚ)/10^21
  decide ((if 33/17 ≤ r.lo then 220000 else 190000) ≤ e.1 ∧ q ≤ line r.l r.lo v ∧ q ≤ line r.l r.hi v)

def Row.check (r : Row) : Bool :=
  decide (0 ≤ r.bound ∧ 0 ≤ r.lo ∧ 0 ≤ r.hi ∧ 0 ≤ r.l ∧
    8 ≤ r.cutoff ∧ r.cutoff ≤ 104 ∧ r.floor ≤ r.c ∧
    (1+r.bound/27) * (1+r.l/2)^2 ≤
      (1+r.bound) * ((1+r.l/2)^2 - (r.c:ℚ)/10^6 - (r.l/2)^2)) &&
    r.test (r.floor,r.diag) && r.low.all r.test

set_option maxHeartbeats 2500000 in
theorem checked (j : ℕ) (hj : j < 11) : (row j).check = true := by
  interval_cases j <;> decide +kernel

theorem parameters (j : ℕ) (hj : j < 11) :
    ((row j).l:ℝ) = multiplier j ∧ ((row j).lo:ℝ) = odds (point j) ∧
    ((row j).hi:ℝ) = odds (point (j+1)) := by
  interval_cases j <;>
    norm_num [multiplier,point,odds,row,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]

end Strichartz.Free.Stability.Hermite
