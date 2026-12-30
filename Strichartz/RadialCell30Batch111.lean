module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch111
import all Strichartz.RadialEndpoint30NormBatch111
public import Strichartz.RadialAssembly30TimeBatch111
import all Strichartz.RadialAssembly30TimeBatch111

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1110 : CellCertificate := {
  arc := arc005
  norm := norm1110
  time := time1110
  geometry := ⟨(41/100),(263993/500000),(964297/1000000),(427747/500000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell1110_valid : cell1110.Valid where
  arc := arc005_valid
  norm := norm1110_valid
  time := time1110_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1111 : CellCertificate := {
  arc := arc009
  norm := norm1111
  time := time1111
  geometry := ⟨(87/200),(35669/62500),(960287/1000000),(219057/250000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1111_valid : cell1111.Valid where
  arc := arc009_valid
  norm := norm1111_valid
  time := time1111_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1112 : CellCertificate := {
  arc := arc012
  norm := norm1112
  time := time1112
  geometry := ⟨(179/400),(35669/62500),(960287/1000000),(219057/250000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1112_valid : cell1112.Valid where
  arc := arc012_valid
  norm := norm1112_valid
  time := time1112_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1113 : CellCertificate := {
  arc := arc014
  norm := norm1113
  time := time1113
  geometry := ⟨(23/50),(35669/62500),(960287/1000000),(219057/250000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1113_valid : cell1113.Valid where
  arc := arc014_valid
  norm := norm1113_valid
  time := time1113_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1114 : CellCertificate := {
  arc := arc017
  norm := norm1114
  time := time1114
  geometry := ⟨(93/200),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1114_valid : cell1114.Valid where
  arc := arc017_valid
  norm := norm1114_valid
  time := time1114_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1115 : CellCertificate := {
  arc := arc018
  norm := norm1115
  time := time1115
  geometry := ⟨(47/100),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1115_valid : cell1115.Valid where
  arc := arc018_valid
  norm := norm1115_valid
  time := time1115_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1116 : CellCertificate := {
  arc := arc019
  norm := norm1116
  time := time1116
  geometry := ⟨(19/40),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1116_valid : cell1116.Valid where
  arc := arc019_valid
  norm := norm1116_valid
  time := time1116_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1117 : CellCertificate := {
  arc := arc020
  norm := norm1117
  time := time1117
  geometry := ⟨(12/25),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1117_valid : cell1117.Valid where
  arc := arc020_valid
  norm := norm1117_valid
  time := time1117_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1118 : CellCertificate := {
  arc := arc021
  norm := norm1118
  time := time1118
  geometry := ⟨(97/200),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1118_valid : cell1118.Valid where
  arc := arc021_valid
  norm := norm1118_valid
  time := time1118_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1119 : CellCertificate := {
  arc := arc022
  norm := norm1119
  time := time1119
  geometry := ⟨(49/100),(10818/15625),(240201/250000),(437059/500000)⟩
  tangent := ⟨141652,36140,100526⟩
}
theorem cell1119_valid : cell1119.Valid where
  arc := arc022_valid
  norm := norm1119_valid
  time := time1119_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
