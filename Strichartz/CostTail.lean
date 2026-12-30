module

public import Strichartz.CostDecay
import all Strichartz.CostDecay

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
namespace Strichartz.Cost.Radial

theorem fourth : J 5 = 3069/8192 := by
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  norm_num [J_zero,J_one] at *
  linarith

set_option maxHeartbeats 2000000 in
theorem high : J 29 = 1439859791725715378255049/9671406556917033397649408 := by
  have h4 := step 4
  have h3 := step 3
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h5 := step 5
  have h6 := step 6
  have h7 := step 7
  have h8 := step 8
  have h9 := step 9
  have h10 := step 10
  have h11 := step 11
  have h12 := step 12
  have h13 := step 13
  have h14 := step 14
  have h15 := step 15
  have h16 := step 16
  have h17 := step 17
  have h18 := step 18
  have h19 := step 19
  have h20 := step 20
  have h21 := step 21
  have h22 := step 22
  have h23 := step 23
  have h24 := step 24
  have h25 := step 25
  have h26 := step 26
  have h27 := step 27
  norm_num [J_zero,J_one] at *
  linarith

theorem one {d : ℕ} (h : 4 ≤ d) : square (d/2) < 1 := by
  apply lt_of_le_of_lt (square_decrease (show 2 ≤ d/2 by omega))
  norm_num [square,bound,weight,fourth]

theorem tail {d : ℕ} (h : 28 ≤ d) : square (d/2) < (47/50:ℝ)^2 := by
  apply lt_of_le_of_lt (square_decrease (show 14 ≤ d/2 by omega))
  norm_num [square,bound,weight,high]

end Strichartz.Cost.Radial
