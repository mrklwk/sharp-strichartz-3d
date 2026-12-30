module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch113
import all Strichartz.RadialEndpoint30NormBatch113
public import Strichartz.RadialAssembly30TimeBatch113
import all Strichartz.RadialAssembly30TimeBatch113

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1130 : CellCertificate := {
  arc := arc033
  norm := norm1130
  time := time1130
  geometry := ⟨(41/80),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1130_valid : cell1130.Valid where
  arc := arc033_valid
  norm := norm1130_valid
  time := time1130_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1131 : CellCertificate := {
  arc := arc035
  norm := norm1131
  time := time1131
  geometry := ⟨(25781/50000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1131_valid : cell1131.Valid where
  arc := arc035_valid
  norm := norm1131_valid
  time := time1131_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1132 : CellCertificate := {
  arc := arc036
  norm := norm1132
  time := time1132
  geometry := ⟨(83/160),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1132_valid : cell1132.Valid where
  arc := arc036_valid
  norm := norm1132_valid
  time := time1132_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1133 : CellCertificate := {
  arc := arc037
  norm := norm1133
  time := time1133
  geometry := ⟨(52187/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1133_valid : cell1133.Valid where
  arc := arc037_valid
  norm := norm1133_valid
  time := time1133_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1134 : CellCertificate := {
  arc := arc038
  norm := norm1134
  time := time1134
  geometry := ⟨(21/40),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1134_valid : cell1134.Valid where
  arc := arc038_valid
  norm := norm1134_valid
  time := time1134_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1135 : CellCertificate := {
  arc := arc039
  norm := norm1135
  time := time1135
  geometry := ⟨(13203/25000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1135_valid : cell1135.Valid where
  arc := arc039_valid
  norm := norm1135_valid
  time := time1135_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1136 : CellCertificate := {
  arc := arc041
  norm := norm1136
  time := time1136
  geometry := ⟨(17/32),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1136_valid : cell1136.Valid where
  arc := arc041_valid
  norm := norm1136_valid
  time := time1136_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1137 : CellCertificate := {
  arc := arc043
  norm := norm1137
  time := time1137
  geometry := ⟨(53437/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1137_valid : cell1137.Valid where
  arc := arc043_valid
  norm := norm1137_valid
  time := time1137_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1138 : CellCertificate := {
  arc := arc045
  norm := norm1138
  time := time1138
  geometry := ⟨(53593/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1138_valid : cell1138.Valid where
  arc := arc045_valid
  norm := norm1138_valid
  time := time1138_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1139 : CellCertificate := {
  arc := arc046
  norm := norm1139
  time := time1139
  geometry := ⟨(43/80),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1139_valid : cell1139.Valid where
  arc := arc046_valid
  norm := norm1139_valid
  time := time1139_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
