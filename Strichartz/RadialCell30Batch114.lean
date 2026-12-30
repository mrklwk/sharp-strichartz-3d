module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch114
import all Strichartz.RadialEndpoint30NormBatch114
public import Strichartz.RadialAssembly30TimeBatch114
import all Strichartz.RadialAssembly30TimeBatch114

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1140 : CellCertificate := {
  arc := arc047
  norm := norm1140
  time := time1140
  geometry := ⟨(26953/50000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1140_valid : cell1140.Valid where
  arc := arc047_valid
  norm := norm1140_valid
  time := time1140_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1141 : CellCertificate := {
  arc := arc048
  norm := norm1141
  time := time1141
  geometry := ⟨(27031/50000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1141_valid : cell1141.Valid where
  arc := arc048_valid
  norm := norm1141_valid
  time := time1141_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1142 : CellCertificate := {
  arc := arc049
  norm := norm1142
  time := time1142
  geometry := ⟨(27109/50000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1142_valid : cell1142.Valid where
  arc := arc049_valid
  norm := norm1142_valid
  time := time1142_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1143 : CellCertificate := {
  arc := arc051
  norm := norm1143
  time := time1143
  geometry := ⟨(87/160),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1143_valid : cell1143.Valid where
  arc := arc051_valid
  norm := norm1143_valid
  time := time1143_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1144 : CellCertificate := {
  arc := arc053
  norm := norm1144
  time := time1144
  geometry := ⟨(54531/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1144_valid : cell1144.Valid where
  arc := arc053_valid
  norm := norm1144_valid
  time := time1144_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1145 : CellCertificate := {
  arc := arc055
  norm := norm1145
  time := time1145
  geometry := ⟨(54609/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1145_valid : cell1145.Valid where
  arc := arc055_valid
  norm := norm1145_valid
  time := time1145_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1146 : CellCertificate := {
  arc := arc057
  norm := norm1146
  time := time1146
  geometry := ⟨(54687/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1146_valid : cell1146.Valid where
  arc := arc057_valid
  norm := norm1146_valid
  time := time1146_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1147 : CellCertificate := {
  arc := arc059
  norm := norm1147
  time := time1147
  geometry := ⟨(10953/20000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1147_valid : cell1147.Valid where
  arc := arc059_valid
  norm := norm1147_valid
  time := time1147_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1148 : CellCertificate := {
  arc := arc061
  norm := norm1148
  time := time1148
  geometry := ⟨(54843/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1148_valid : cell1148.Valid where
  arc := arc061_valid
  norm := norm1148_valid
  time := time1148_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1149 : CellCertificate := {
  arc := arc063
  norm := norm1149
  time := time1149
  geometry := ⟨(54921/100000),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1149_valid : cell1149.Valid where
  arc := arc063_valid
  norm := norm1149_valid
  time := time1149_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
