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

private theorem row43_0 : checkPrice block43[0] = true := by decide +kernel
private theorem row43_1 : checkPrice block43[1] = true := by decide +kernel
private theorem row43_2 : checkPrice block43[2] = true := by decide +kernel
private theorem row43_3 : checkPrice block43[3] = true := by decide +kernel
private theorem row43_4 : checkPrice block43[4] = true := by decide +kernel
private theorem row43_5 : checkPrice block43[5] = true := by decide +kernel
private theorem row43_6 : checkPrice block43[6] = true := by decide +kernel
private theorem row43_7 : checkPrice block43[7] = true := by decide +kernel
private theorem row43_8 : checkPrice block43[8] = true := by decide +kernel
private theorem row43_9 : checkPrice block43[9] = true := by decide +kernel
private theorem row43_10 : checkPrice block43[10] = true := by decide +kernel
private theorem row43_11 : checkPrice block43[11] = true := by decide +kernel
private theorem row43_12 : checkPrice block43[12] = true := by decide +kernel
private theorem row43_13 : checkPrice block43[13] = true := by decide +kernel
private theorem row43_14 : checkPrice block43[14] = true := by decide +kernel
private theorem row43_15 : checkPrice block43[15] = true := by decide +kernel
private theorem row43_16 : checkPrice block43[16] = true := by decide +kernel
private theorem row43_17 : checkPrice block43[17] = true := by decide +kernel
private theorem row43_18 : checkPrice block43[18] = true := by decide +kernel
private theorem row43_19 : checkPrice block43[19] = true := by decide +kernel
private theorem row43_20 : checkPrice block43[20] = true := by decide +kernel
private theorem row43_21 : checkPrice block43[21] = true := by decide +kernel
private theorem row43_22 : checkPrice block43[22] = true := by decide +kernel
private theorem row43_23 : checkPrice block43[23] = true := by decide +kernel
private theorem row43_24 : checkPrice block43[24] = true := by decide +kernel
private theorem row43_25 : checkPrice block43[25] = true := by decide +kernel
private theorem row43_26 : checkPrice block43[26] = true := by decide +kernel
private theorem row43_27 : checkPrice block43[27] = true := by decide +kernel
private theorem row43_28 : checkPrice block43[28] = true := by decide +kernel
private theorem row43_29 : checkPrice block43[29] = true := by decide +kernel

theorem fees43 : block43.all checkPrice = true := by
  have he : block43 = [block43[0], block43[1], block43[2], block43[3], block43[4], block43[5], block43[6], block43[7], block43[8], block43[9], block43[10], block43[11], block43[12], block43[13], block43[14], block43[15], block43[16], block43[17], block43[18], block43[19], block43[20], block43[21], block43[22], block43[23], block43[24], block43[25], block43[26], block43[27], block43[28], block43[29]] := rfl
  conv_lhs => rw [he]
  simp only [List.all_cons,List.all_nil, Bool.and_true,
    row43_0,row43_1,row43_2,row43_3,row43_4,
    row43_5,row43_6,row43_7,row43_8,row43_9,
    row43_10,row43_11,row43_12,row43_13,row43_14,
    row43_15,row43_16,row43_17,row43_18,row43_19,
    row43_20,row43_21,row43_22,row43_23,row43_24,
    row43_25,row43_26,row43_27,row43_28,row43_29]

end Strichartz.Free.Gauss.Zonal
