module

public import Strichartz.SphFee
import all Strichartz.SphFee

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact integer bounds on angular and radial coefficients. -/
namespace Strichartz.Free.Gauss.Zonal
open Cost.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row42_0 : checkPrice block42[0] = true := by decide +kernel
private theorem row42_1 : checkPrice block42[1] = true := by decide +kernel
private theorem row42_2 : checkPrice block42[2] = true := by decide +kernel
private theorem row42_3 : checkPrice block42[3] = true := by decide +kernel
private theorem row42_4 : checkPrice block42[4] = true := by decide +kernel
private theorem row42_5 : checkPrice block42[5] = true := by decide +kernel
private theorem row42_6 : checkPrice block42[6] = true := by decide +kernel
private theorem row42_7 : checkPrice block42[7] = true := by decide +kernel
private theorem row42_8 : checkPrice block42[8] = true := by decide +kernel
private theorem row42_9 : checkPrice block42[9] = true := by decide +kernel
private theorem row42_10 : checkPrice block42[10] = true := by decide +kernel
private theorem row42_11 : checkPrice block42[11] = true := by decide +kernel
private theorem row42_12 : checkPrice block42[12] = true := by decide +kernel
private theorem row42_13 : checkPrice block42[13] = true := by decide +kernel
private theorem row42_14 : checkPrice block42[14] = true := by decide +kernel
private theorem row42_15 : checkPrice block42[15] = true := by decide +kernel
private theorem row42_16 : checkPrice block42[16] = true := by decide +kernel
private theorem row42_17 : checkPrice block42[17] = true := by decide +kernel
private theorem row42_18 : checkPrice block42[18] = true := by decide +kernel
private theorem row42_19 : checkPrice block42[19] = true := by decide +kernel
private theorem row42_20 : checkPrice block42[20] = true := by decide +kernel
private theorem row42_21 : checkPrice block42[21] = true := by decide +kernel
private theorem row42_22 : checkPrice block42[22] = true := by decide +kernel
private theorem row42_23 : checkPrice block42[23] = true := by decide +kernel
private theorem row42_24 : checkPrice block42[24] = true := by decide +kernel
private theorem row42_25 : checkPrice block42[25] = true := by decide +kernel
private theorem row42_26 : checkPrice block42[26] = true := by decide +kernel
private theorem row42_27 : checkPrice block42[27] = true := by decide +kernel
private theorem row42_28 : checkPrice block42[28] = true := by decide +kernel
private theorem row42_29 : checkPrice block42[29] = true := by decide +kernel

theorem fees42 : block42.all checkPrice = true := by
  have he : block42 = [block42[0], block42[1], block42[2], block42[3], block42[4], block42[5], block42[6], block42[7], block42[8], block42[9], block42[10], block42[11], block42[12], block42[13], block42[14], block42[15], block42[16], block42[17], block42[18], block42[19], block42[20], block42[21], block42[22], block42[23], block42[24], block42[25], block42[26], block42[27], block42[28], block42[29]] := rfl
  conv_lhs => rw [he]
  simp only [List.all_cons,List.all_nil, Bool.and_true,
    row42_0,row42_1,row42_2,row42_3,row42_4,
    row42_5,row42_6,row42_7,row42_8,row42_9,
    row42_10,row42_11,row42_12,row42_13,row42_14,
    row42_15,row42_16,row42_17,row42_18,row42_19,
    row42_20,row42_21,row42_22,row42_23,row42_24,
    row42_25,row42_26,row42_27,row42_28,row42_29]

end Strichartz.Free.Gauss.Zonal
