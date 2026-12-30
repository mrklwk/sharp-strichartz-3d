module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch123
import all Strichartz.RadialEndpoint30NormBatch123
public import Strichartz.RadialAssembly30TimeBatch123
import all Strichartz.RadialAssembly30TimeBatch123

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1230 : CellCertificate := {
  arc := arc082
  norm := norm1230
  time := time1230
  geometry := ⟨(28281/50000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1230_valid : cell1230.Valid where
  arc := arc082_valid
  norm := norm1230_valid
  time := time1230_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1231 : CellCertificate := {
  arc := arc084
  norm := norm1231
  time := time1231
  geometry := ⟨(91/160),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1231_valid : cell1231.Valid where
  arc := arc084_valid
  norm := norm1231_valid
  time := time1231_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1232 : CellCertificate := {
  arc := arc085
  norm := norm1232
  time := time1232
  geometry := ⟨(57187/100000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1232_valid : cell1232.Valid where
  arc := arc085_valid
  norm := norm1232_valid
  time := time1232_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1233 : CellCertificate := {
  arc := arc086
  norm := norm1233
  time := time1233
  geometry := ⟨(23/40),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1233_valid : cell1233.Valid where
  arc := arc086_valid
  norm := norm1233_valid
  time := time1233_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1234 : CellCertificate := {
  arc := arc087
  norm := norm1234
  time := time1234
  geometry := ⟨(14453/25000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1234_valid : cell1234.Valid where
  arc := arc087_valid
  norm := norm1234_valid
  time := time1234_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1235 : CellCertificate := {
  arc := arc088
  norm := norm1235
  time := time1235
  geometry := ⟨(93/160),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1235_valid : cell1235.Valid where
  arc := arc088_valid
  norm := norm1235_valid
  time := time1235_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1236 : CellCertificate := {
  arc := arc089
  norm := norm1236
  time := time1236
  geometry := ⟨(58437/100000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1236_valid : cell1236.Valid where
  arc := arc089_valid
  norm := norm1236_valid
  time := time1236_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1237 : CellCertificate := {
  arc := arc090
  norm := norm1237
  time := time1237
  geometry := ⟨(47/80),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1237_valid : cell1237.Valid where
  arc := arc090_valid
  norm := norm1237_valid
  time := time1237_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1238 : CellCertificate := {
  arc := arc091
  norm := norm1238
  time := time1238
  geometry := ⟨(29531/50000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1238_valid : cell1238.Valid where
  arc := arc091_valid
  norm := norm1238_valid
  time := time1238_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1239 : CellCertificate := {
  arc := arc092
  norm := norm1239
  time := time1239
  geometry := ⟨(19/32),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1239_valid : cell1239.Valid where
  arc := arc092_valid
  norm := norm1239_valid
  time := time1239_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
