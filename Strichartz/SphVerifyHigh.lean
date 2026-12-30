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

private theorem row41_0 : checkPrice block41[0] = true := by decide +kernel
private theorem row41_1 : checkPrice block41[1] = true := by decide +kernel
private theorem row41_2 : checkPrice block41[2] = true := by decide +kernel
private theorem row41_3 : checkPrice block41[3] = true := by decide +kernel
private theorem row41_4 : checkPrice block41[4] = true := by decide +kernel
private theorem row41_5 : checkPrice block41[5] = true := by decide +kernel
private theorem row41_6 : checkPrice block41[6] = true := by decide +kernel
private theorem row41_7 : checkPrice block41[7] = true := by decide +kernel
private theorem row41_8 : checkPrice block41[8] = true := by decide +kernel
private theorem row41_9 : checkPrice block41[9] = true := by decide +kernel
private theorem row41_10 : checkPrice block41[10] = true := by decide +kernel
private theorem row41_11 : checkPrice block41[11] = true := by decide +kernel
private theorem row41_12 : checkPrice block41[12] = true := by decide +kernel
private theorem row41_13 : checkPrice block41[13] = true := by decide +kernel
private theorem row41_14 : checkPrice block41[14] = true := by decide +kernel
private theorem row41_15 : checkPrice block41[15] = true := by decide +kernel
private theorem row41_16 : checkPrice block41[16] = true := by decide +kernel
private theorem row41_17 : checkPrice block41[17] = true := by decide +kernel
private theorem row41_18 : checkPrice block41[18] = true := by decide +kernel
private theorem row41_19 : checkPrice block41[19] = true := by decide +kernel
private theorem row41_20 : checkPrice block41[20] = true := by decide +kernel
private theorem row41_21 : checkPrice block41[21] = true := by decide +kernel
private theorem row41_22 : checkPrice block41[22] = true := by decide +kernel
private theorem row41_23 : checkPrice block41[23] = true := by decide +kernel
private theorem row41_24 : checkPrice block41[24] = true := by decide +kernel
private theorem row41_25 : checkPrice block41[25] = true := by decide +kernel
private theorem row41_26 : checkPrice block41[26] = true := by decide +kernel
private theorem row41_27 : checkPrice block41[27] = true := by decide +kernel
private theorem row41_28 : checkPrice block41[28] = true := by decide +kernel
private theorem row41_29 : checkPrice block41[29] = true := by decide +kernel

theorem fees41 : block41.all checkPrice = true := by
  have he : block41 = [block41[0], block41[1], block41[2], block41[3], block41[4], block41[5], block41[6], block41[7], block41[8], block41[9], block41[10], block41[11], block41[12], block41[13], block41[14], block41[15], block41[16], block41[17], block41[18], block41[19], block41[20], block41[21], block41[22], block41[23], block41[24], block41[25], block41[26], block41[27], block41[28], block41[29]] := rfl
  conv_lhs => rw [he]
  simp only [List.all_cons,List.all_nil, Bool.and_true,
    row41_0,row41_1,row41_2,row41_3,row41_4,
    row41_5,row41_6,row41_7,row41_8,row41_9,
    row41_10,row41_11,row41_12,row41_13,row41_14,
    row41_15,row41_16,row41_17,row41_18,row41_19,
    row41_20,row41_21,row41_22,row41_23,row41_24,
    row41_25,row41_26,row41_27,row41_28,row41_29]

end Strichartz.Free.Gauss.Zonal
