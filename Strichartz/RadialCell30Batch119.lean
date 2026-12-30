module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch119
import all Strichartz.RadialEndpoint30NormBatch119
public import Strichartz.RadialAssembly30TimeBatch119
import all Strichartz.RadialAssembly30TimeBatch119

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1190 : CellCertificate := {
  arc := arc023
  norm := norm1190
  time := time1190
  geometry := ⟨(197/400),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1190_valid : cell1190.Valid where
  arc := arc023_valid
  norm := norm1190_valid
  time := time1190_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1191 : CellCertificate := {
  arc := arc024
  norm := norm1191
  time := time1191
  geometry := ⟨(99/200),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1191_valid : cell1191.Valid where
  arc := arc024_valid
  norm := norm1191_valid
  time := time1191_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1192 : CellCertificate := {
  arc := arc025
  norm := norm1192
  time := time1192
  geometry := ⟨(199/400),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1192_valid : cell1192.Valid where
  arc := arc025_valid
  norm := norm1192_valid
  time := time1192_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1193 : CellCertificate := {
  arc := arc026
  norm := norm1193
  time := time1193
  geometry := ⟨(1/2),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1193_valid : cell1193.Valid where
  arc := arc026_valid
  norm := norm1193_valid
  time := time1193_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1194 : CellCertificate := {
  arc := arc027
  norm := norm1194
  time := time1194
  geometry := ⟨(12539/25000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1194_valid : cell1194.Valid where
  arc := arc027_valid
  norm := norm1194_valid
  time := time1194_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1195 : CellCertificate := {
  arc := arc028
  norm := norm1195
  time := time1195
  geometry := ⟨(6289/12500),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1195_valid : cell1195.Valid where
  arc := arc028_valid
  norm := norm1195_valid
  time := time1195_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1196 : CellCertificate := {
  arc := arc029
  norm := norm1196
  time := time1196
  geometry := ⟨(12617/25000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1196_valid : cell1196.Valid where
  arc := arc029_valid
  norm := norm1196_valid
  time := time1196_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1197 : CellCertificate := {
  arc := arc030
  norm := norm1197
  time := time1197
  geometry := ⟨(81/160),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1197_valid : cell1197.Valid where
  arc := arc030_valid
  norm := norm1197_valid
  time := time1197_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1198 : CellCertificate := {
  arc := arc031
  norm := norm1198
  time := time1198
  geometry := ⟨(50781/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1198_valid : cell1198.Valid where
  arc := arc031_valid
  norm := norm1198_valid
  time := time1198_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1199 : CellCertificate := {
  arc := arc032
  norm := norm1199
  time := time1199
  geometry := ⟨(50937/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1199_valid : cell1199.Valid where
  arc := arc032_valid
  norm := norm1199_valid
  time := time1199_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
