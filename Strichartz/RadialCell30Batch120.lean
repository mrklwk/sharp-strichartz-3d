module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch120
import all Strichartz.RadialEndpoint30NormBatch120
public import Strichartz.RadialAssembly30TimeBatch120
import all Strichartz.RadialAssembly30TimeBatch120

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1200 : CellCertificate := {
  arc := arc033
  norm := norm1200
  time := time1200
  geometry := ⟨(51093/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1200_valid : cell1200.Valid where
  arc := arc033_valid
  norm := norm1200_valid
  time := time1200_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1201 : CellCertificate := {
  arc := arc034
  norm := norm1201
  time := time1201
  geometry := ⟨(41/80),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1201_valid : cell1201.Valid where
  arc := arc034_valid
  norm := norm1201_valid
  time := time1201_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1202 : CellCertificate := {
  arc := arc035
  norm := norm1202
  time := time1202
  geometry := ⟨(25781/50000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1202_valid : cell1202.Valid where
  arc := arc035_valid
  norm := norm1202_valid
  time := time1202_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1203 : CellCertificate := {
  arc := arc036
  norm := norm1203
  time := time1203
  geometry := ⟨(83/160),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1203_valid : cell1203.Valid where
  arc := arc036_valid
  norm := norm1203_valid
  time := time1203_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1204 : CellCertificate := {
  arc := arc037
  norm := norm1204
  time := time1204
  geometry := ⟨(52187/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1204_valid : cell1204.Valid where
  arc := arc037_valid
  norm := norm1204_valid
  time := time1204_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1205 : CellCertificate := {
  arc := arc038
  norm := norm1205
  time := time1205
  geometry := ⟨(21/40),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1205_valid : cell1205.Valid where
  arc := arc038_valid
  norm := norm1205_valid
  time := time1205_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1206 : CellCertificate := {
  arc := arc039
  norm := norm1206
  time := time1206
  geometry := ⟨(13203/25000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1206_valid : cell1206.Valid where
  arc := arc039_valid
  norm := norm1206_valid
  time := time1206_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1207 : CellCertificate := {
  arc := arc041
  norm := norm1207
  time := time1207
  geometry := ⟨(17/32),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1207_valid : cell1207.Valid where
  arc := arc041_valid
  norm := norm1207_valid
  time := time1207_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1208 : CellCertificate := {
  arc := arc043
  norm := norm1208
  time := time1208
  geometry := ⟨(53281/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1208_valid : cell1208.Valid where
  arc := arc043_valid
  norm := norm1208_valid
  time := time1208_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1209 : CellCertificate := {
  arc := arc044
  norm := norm1209
  time := time1209
  geometry := ⟨(53437/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1209_valid : cell1209.Valid where
  arc := arc044_valid
  norm := norm1209_valid
  time := time1209_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
