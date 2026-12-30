module

public import Strichartz.ArcJointSigns
import all Strichartz.ArcJointSigns

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A supporting line at a = 1/5. After removing the double zero at 1,
division by (s - 7932/10000)² gives a quotient and a linear remainder
whose coefficients are all positive. -/
noncomputable section
namespace Strichartz.Schmidt.Joint

set_option maxHeartbeats 2000000 in
theorem seed_support : SupportingLine (1/5) (678/10000) (7078/10000)
    ((4-14*(1/5)+10*(1078/10000))/3) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro s hs
  have h (i : ℕ) := mul_nonneg (sq_nonneg (s-1)) (mul_nonneg
    (sq_nonneg (s-7932/10000)) (pow_nonneg hs i))
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,sq_nonneg (s-1),
    mul_nonneg (sq_nonneg (s-1)) hs]

end Strichartz.Schmidt.Joint
