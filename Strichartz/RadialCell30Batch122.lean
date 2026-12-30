module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch122
import all Strichartz.RadialEndpoint30NormBatch122
public import Strichartz.RadialAssembly30TimeBatch122
import all Strichartz.RadialAssembly30TimeBatch122

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1220 : CellCertificate := {
  arc := arc059
  norm := norm1220
  time := time1220
  geometry := ⟨(10953/20000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1220_valid : cell1220.Valid where
  arc := arc059_valid
  norm := norm1220_valid
  time := time1220_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1221 : CellCertificate := {
  arc := arc061
  norm := norm1221
  time := time1221
  geometry := ⟨(54843/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1221_valid : cell1221.Valid where
  arc := arc061_valid
  norm := norm1221_valid
  time := time1221_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1222 : CellCertificate := {
  arc := arc063
  norm := norm1222
  time := time1222
  geometry := ⟨(54921/100000),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1222_valid : cell1222.Valid where
  arc := arc063_valid
  norm := norm1222_valid
  time := time1222_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1223 : CellCertificate := {
  arc := arc065
  norm := norm1223
  time := time1223
  geometry := ⟨(11/20),(749211/1000000),(960691/1000000),(866809/1000000)⟩
  tangent := ⟨144649,37684,99131⟩
}
theorem cell1223_valid : cell1223.Valid where
  arc := arc065_valid
  norm := norm1223_valid
  time := time1223_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1224 : CellCertificate := {
  arc := arc069
  norm := norm1224
  time := time1224
  geometry := ⟨(13789/25000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1224_valid : cell1224.Valid where
  arc := arc069_valid
  norm := norm1224_valid
  time := time1224_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1225 : CellCertificate := {
  arc := arc073
  norm := norm1225
  time := time1225
  geometry := ⟨(3457/6250),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1225_valid : cell1225.Valid where
  arc := arc073_valid
  norm := norm1225_valid
  time := time1225_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1226 : CellCertificate := {
  arc := arc075
  norm := norm1226
  time := time1226
  geometry := ⟨(13867/25000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1226_valid : cell1226.Valid where
  arc := arc075_valid
  norm := norm1226_valid
  time := time1226_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1227 : CellCertificate := {
  arc := arc077
  norm := norm1227
  time := time1227
  geometry := ⟨(89/160),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1227_valid : cell1227.Valid where
  arc := arc077_valid
  norm := norm1227_valid
  time := time1227_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1228 : CellCertificate := {
  arc := arc078
  norm := norm1228
  time := time1228
  geometry := ⟨(55937/100000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1228_valid : cell1228.Valid where
  arc := arc078_valid
  norm := norm1228_valid
  time := time1228_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1229 : CellCertificate := {
  arc := arc080
  norm := norm1229
  time := time1229
  geometry := ⟨(9/16),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1229_valid : cell1229.Valid where
  arc := arc080_valid
  norm := norm1229_valid
  time := time1229_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
