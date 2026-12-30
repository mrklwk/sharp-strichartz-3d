module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch104
import all Strichartz.RadialEndpoint30NormBatch104
public import Strichartz.RadialAssembly30TimeBatch104
import all Strichartz.RadialAssembly30TimeBatch104

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1040 : CellCertificate := {
  arc := arc098
  norm := norm1040
  time := time1040
  geometry := ⟨(31/50),(403497/500000),(953349/1000000),(10671/12500)⟩
  tangent := ⟨135639,33093,103462⟩
}
theorem cell1040_valid : cell1040.Valid where
  arc := arc098_valid
  norm := norm1040_valid
  time := time1040_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1041 : CellCertificate := {
  arc := arc100
  norm := norm1041
  time := time1041
  geometry := ⟨(16/25),(403497/500000),(953349/1000000),(10671/12500)⟩
  tangent := ⟨135639,33093,103462⟩
}
theorem cell1041_valid : cell1041.Valid where
  arc := arc100_valid
  norm := norm1041_valid
  time := time1041_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1042 : CellCertificate := {
  arc := arc102
  norm := norm1042
  time := time1042
  geometry := ⟨(33/50),(403497/500000),(953349/1000000),(10671/12500)⟩
  tangent := ⟨135639,33093,103462⟩
}
theorem cell1042_valid : cell1042.Valid where
  arc := arc102_valid
  norm := norm1042_valid
  time := time1042_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1043 : CellCertificate := {
  arc := arc104
  norm := norm1043
  time := time1043
  geometry := ⟨(17/25),(403497/500000),(953349/1000000),(10671/12500)⟩
  tangent := ⟨135639,33093,103462⟩
}
theorem cell1043_valid : cell1043.Valid where
  arc := arc104_valid
  norm := norm1043_valid
  time := time1043_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1044 : CellCertificate := {
  arc := arc105
  norm := norm1044
  time := time1044
  geometry := ⟨(37/50),(852397/1000000),(944303/1000000),(852033/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1044_valid : cell1044.Valid where
  arc := arc105_valid
  norm := norm1044_valid
  time := time1044_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1045 : CellCertificate := {
  arc := arc106
  norm := norm1045
  time := time1045
  geometry := ⟨(4/5),(852397/1000000),(944303/1000000),(852033/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1045_valid : cell1045.Valid where
  arc := arc106_valid
  norm := norm1045_valid
  time := time1045_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1046 : CellCertificate := {
  arc := arc107
  norm := norm1046
  time := time1046
  geometry := ⟨1,(69/100),(465067/500000),(856769/1000000)⟩
  tangent := ⟨134078,32316,104253⟩
}
theorem cell1046_valid : cell1046.Valid where
  arc := arc107_valid
  norm := norm1046_valid
  time := time1046_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1047 : CellCertificate := {
  arc := arc000
  norm := norm1047
  time := time1047
  geometry := ⟨(41/200),(105657/200000),(481973/500000),(427261/500000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1047_valid : cell1047.Valid where
  arc := arc000_valid
  norm := norm1047_valid
  time := time1047_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1048 : CellCertificate := {
  arc := arc004
  norm := norm1048
  time := time1048
  geometry := ⟨(123/400),(105657/200000),(481973/500000),(427261/500000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1048_valid : cell1048.Valid where
  arc := arc004_valid
  norm := norm1048_valid
  time := time1048_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1049 : CellCertificate := {
  arc := arc005
  norm := norm1049
  time := time1049
  geometry := ⟨(41/100),(105657/200000),(481973/500000),(427261/500000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1049_valid : cell1049.Valid where
  arc := arc005_valid
  norm := norm1049_valid
  time := time1049_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
