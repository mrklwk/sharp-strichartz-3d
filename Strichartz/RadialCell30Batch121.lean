module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch121
import all Strichartz.RadialEndpoint30NormBatch121
public import Strichartz.RadialAssembly30TimeBatch121
import all Strichartz.RadialAssembly30TimeBatch121

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1210 : CellCertificate := {
  arc := arc045
  norm := norm1210
  time := time1210
  geometry := ⟨(53593/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1210_valid : cell1210.Valid where
  arc := arc045_valid
  norm := norm1210_valid
  time := time1210_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1211 : CellCertificate := {
  arc := arc046
  norm := norm1211
  time := time1211
  geometry := ⟨(43/80),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1211_valid : cell1211.Valid where
  arc := arc046_valid
  norm := norm1211_valid
  time := time1211_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1212 : CellCertificate := {
  arc := arc047
  norm := norm1212
  time := time1212
  geometry := ⟨(26953/50000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1212_valid : cell1212.Valid where
  arc := arc047_valid
  norm := norm1212_valid
  time := time1212_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1213 : CellCertificate := {
  arc := arc048
  norm := norm1213
  time := time1213
  geometry := ⟨(27031/50000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1213_valid : cell1213.Valid where
  arc := arc048_valid
  norm := norm1213_valid
  time := time1213_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1214 : CellCertificate := {
  arc := arc049
  norm := norm1214
  time := time1214
  geometry := ⟨(27109/50000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1214_valid : cell1214.Valid where
  arc := arc049_valid
  norm := norm1214_valid
  time := time1214_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1215 : CellCertificate := {
  arc := arc051
  norm := norm1215
  time := time1215
  geometry := ⟨(87/160),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1215_valid : cell1215.Valid where
  arc := arc051_valid
  norm := norm1215_valid
  time := time1215_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1216 : CellCertificate := {
  arc := arc053
  norm := norm1216
  time := time1216
  geometry := ⟨(54453/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1216_valid : cell1216.Valid where
  arc := arc053_valid
  norm := norm1216_valid
  time := time1216_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1217 : CellCertificate := {
  arc := arc054
  norm := norm1217
  time := time1217
  geometry := ⟨(54531/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1217_valid : cell1217.Valid where
  arc := arc054_valid
  norm := norm1217_valid
  time := time1217_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1218 : CellCertificate := {
  arc := arc055
  norm := norm1218
  time := time1218
  geometry := ⟨(54609/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1218_valid : cell1218.Valid where
  arc := arc055_valid
  norm := norm1218_valid
  time := time1218_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1219 : CellCertificate := {
  arc := arc057
  norm := norm1219
  time := time1219
  geometry := ⟨(54687/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1219_valid : cell1219.Valid where
  arc := arc057_valid
  norm := norm1219_valid
  time := time1219_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
