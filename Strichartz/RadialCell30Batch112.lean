module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch112
import all Strichartz.RadialEndpoint30NormBatch112
public import Strichartz.RadialAssembly30TimeBatch112
import all Strichartz.RadialAssembly30TimeBatch112

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1120 : CellCertificate := {
  arc := arc023
  norm := norm1120
  time := time1120
  geometry := ⟨(197/400),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1120_valid : cell1120.Valid where
  arc := arc023_valid
  norm := norm1120_valid
  time := time1120_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1121 : CellCertificate := {
  arc := arc024
  norm := norm1121
  time := time1121
  geometry := ⟨(99/200),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1121_valid : cell1121.Valid where
  arc := arc024_valid
  norm := norm1121_valid
  time := time1121_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1122 : CellCertificate := {
  arc := arc025
  norm := norm1122
  time := time1122
  geometry := ⟨(199/400),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1122_valid : cell1122.Valid where
  arc := arc025_valid
  norm := norm1122_valid
  time := time1122_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1123 : CellCertificate := {
  arc := arc026
  norm := norm1123
  time := time1123
  geometry := ⟨(1/2),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1123_valid : cell1123.Valid where
  arc := arc026_valid
  norm := norm1123_valid
  time := time1123_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1124 : CellCertificate := {
  arc := arc027
  norm := norm1124
  time := time1124
  geometry := ⟨(12539/25000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1124_valid : cell1124.Valid where
  arc := arc027_valid
  norm := norm1124_valid
  time := time1124_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1125 : CellCertificate := {
  arc := arc028
  norm := norm1125
  time := time1125
  geometry := ⟨(6289/12500),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1125_valid : cell1125.Valid where
  arc := arc028_valid
  norm := norm1125_valid
  time := time1125_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1126 : CellCertificate := {
  arc := arc029
  norm := norm1126
  time := time1126
  geometry := ⟨(12617/25000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1126_valid : cell1126.Valid where
  arc := arc029_valid
  norm := norm1126_valid
  time := time1126_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1127 : CellCertificate := {
  arc := arc030
  norm := norm1127
  time := time1127
  geometry := ⟨(81/160),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1127_valid : cell1127.Valid where
  arc := arc030_valid
  norm := norm1127_valid
  time := time1127_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1128 : CellCertificate := {
  arc := arc031
  norm := norm1128
  time := time1128
  geometry := ⟨(50781/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1128_valid : cell1128.Valid where
  arc := arc031_valid
  norm := norm1128_valid
  time := time1128_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1129 : CellCertificate := {
  arc := arc032
  norm := norm1129
  time := time1129
  geometry := ⟨(50937/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1129_valid : cell1129.Valid where
  arc := arc032_valid
  norm := norm1129_valid
  time := time1129_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
