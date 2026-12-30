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

private theorem row40_0 : checkPrice block40[0] = true := by decide +kernel
private theorem row40_1 : checkPrice block40[1] = true := by decide +kernel
private theorem row40_2 : checkPrice block40[2] = true := by decide +kernel
private theorem row40_3 : checkPrice block40[3] = true := by decide +kernel
private theorem row40_4 : checkPrice block40[4] = true := by decide +kernel
private theorem row40_5 : checkPrice block40[5] = true := by decide +kernel
private theorem row40_6 : checkPrice block40[6] = true := by decide +kernel
private theorem row40_7 : checkPrice block40[7] = true := by decide +kernel
private theorem row40_8 : checkPrice block40[8] = true := by decide +kernel
private theorem row40_9 : checkPrice block40[9] = true := by decide +kernel
private theorem row40_10 : checkPrice block40[10] = true := by decide +kernel
private theorem row40_11 : checkPrice block40[11] = true := by decide +kernel
private theorem row40_12 : checkPrice block40[12] = true := by decide +kernel
private theorem row40_13 : checkPrice block40[13] = true := by decide +kernel
private theorem row40_14 : checkPrice block40[14] = true := by decide +kernel
private theorem row40_15 : checkPrice block40[15] = true := by decide +kernel
private theorem row40_16 : checkPrice block40[16] = true := by decide +kernel
private theorem row40_17 : checkPrice block40[17] = true := by decide +kernel
private theorem row40_18 : checkPrice block40[18] = true := by decide +kernel
private theorem row40_19 : checkPrice block40[19] = true := by decide +kernel
private theorem row40_20 : checkPrice block40[20] = true := by decide +kernel
private theorem row40_21 : checkPrice block40[21] = true := by decide +kernel
private theorem row40_22 : checkPrice block40[22] = true := by decide +kernel
private theorem row40_23 : checkPrice block40[23] = true := by decide +kernel
private theorem row40_24 : checkPrice block40[24] = true := by decide +kernel
private theorem row40_25 : checkPrice block40[25] = true := by decide +kernel
private theorem row40_26 : checkPrice block40[26] = true := by decide +kernel
private theorem row40_27 : checkPrice block40[27] = true := by decide +kernel
private theorem row40_28 : checkPrice block40[28] = true := by decide +kernel
private theorem row40_29 : checkPrice block40[29] = true := by decide +kernel

theorem fees40 : block40.all checkPrice = true := by
  have he : block40 = [block40[0], block40[1], block40[2], block40[3], block40[4], block40[5], block40[6], block40[7], block40[8], block40[9], block40[10], block40[11], block40[12], block40[13], block40[14], block40[15], block40[16], block40[17], block40[18], block40[19], block40[20], block40[21], block40[22], block40[23], block40[24], block40[25], block40[26], block40[27], block40[28], block40[29]] := rfl
  conv_lhs => rw [he]
  simp only [List.all_cons,List.all_nil, Bool.and_true,
    row40_0,row40_1,row40_2,row40_3,row40_4,
    row40_5,row40_6,row40_7,row40_8,row40_9,
    row40_10,row40_11,row40_12,row40_13,row40_14,
    row40_15,row40_16,row40_17,row40_18,row40_19,
    row40_20,row40_21,row40_22,row40_23,row40_24,
    row40_25,row40_26,row40_27,row40_28,row40_29]

end Strichartz.Free.Gauss.Zonal
