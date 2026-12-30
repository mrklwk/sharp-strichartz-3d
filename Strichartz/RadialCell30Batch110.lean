module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch110
import all Strichartz.RadialEndpoint30NormBatch110
public import Strichartz.RadialAssembly30TimeBatch110
import all Strichartz.RadialAssembly30TimeBatch110

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1100 : CellCertificate := {
  arc := arc097
  norm := norm1100
  time := time1100
  geometry := ⟨(61/100),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1100_valid : cell1100.Valid where
  arc := arc097_valid
  norm := norm1100_valid
  time := time1100_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1101 : CellCertificate := {
  arc := arc098
  norm := norm1101
  time := time1101
  geometry := ⟨(31/50),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1101_valid : cell1101.Valid where
  arc := arc098_valid
  norm := norm1101_valid
  time := time1101_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1102 : CellCertificate := {
  arc := arc100
  norm := norm1102
  time := time1102
  geometry := ⟨(16/25),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1102_valid : cell1102.Valid where
  arc := arc100_valid
  norm := norm1102_valid
  time := time1102_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1103 : CellCertificate := {
  arc := arc102
  norm := norm1103
  time := time1103
  geometry := ⟨(33/50),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1103_valid : cell1103.Valid where
  arc := arc102_valid
  norm := norm1103_valid
  time := time1103_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1104 : CellCertificate := {
  arc := arc104
  norm := norm1104
  time := time1104
  geometry := ⟨(17/25),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1104_valid : cell1104.Valid where
  arc := arc104_valid
  norm := norm1104_valid
  time := time1104_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1105 : CellCertificate := {
  arc := arc105
  norm := norm1105
  time := time1105
  geometry := ⟨(37/50),(42653/50000),(944311/1000000),(853259/1000000)⟩
  tangent := ⟨137814,34188,102376⟩
}
theorem cell1105_valid : cell1105.Valid where
  arc := arc105_valid
  norm := norm1105_valid
  time := time1105_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1106 : CellCertificate := {
  arc := arc106
  norm := norm1106
  time := time1106
  geometry := ⟨(4/5),(42653/50000),(944311/1000000),(853259/1000000)⟩
  tangent := ⟨137814,34188,102376⟩
}
theorem cell1106_valid : cell1106.Valid where
  arc := arc106_valid
  norm := norm1106_valid
  time := time1106_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1107 : CellCertificate := {
  arc := arc107
  norm := norm1107
  time := time1107
  geometry := ⟨1,(69/100),(14534/15625),(428981/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1107_valid : cell1107.Valid where
  arc := arc107_valid
  norm := norm1107_valid
  time := time1107_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1108 : CellCertificate := {
  arc := arc000
  norm := norm1108
  time := time1108
  geometry := ⟨(41/200),(263993/500000),(964297/1000000),(427747/500000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell1108_valid : cell1108.Valid where
  arc := arc000_valid
  norm := norm1108_valid
  time := time1108_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1109 : CellCertificate := {
  arc := arc004
  norm := norm1109
  time := time1109
  geometry := ⟨(123/400),(263993/500000),(964297/1000000),(427747/500000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell1109_valid : cell1109.Valid where
  arc := arc004_valid
  norm := norm1109_valid
  time := time1109_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
