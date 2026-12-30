module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch117
import all Strichartz.RadialEndpoint30NormBatch117
public import Strichartz.RadialAssembly30TimeBatch117
import all Strichartz.RadialAssembly30TimeBatch117

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1170 : CellCertificate := {
  arc := arc098
  norm := norm1170
  time := time1170
  geometry := ⟨(31/50),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1170_valid : cell1170.Valid where
  arc := arc098_valid
  norm := norm1170_valid
  time := time1170_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1171 : CellCertificate := {
  arc := arc100
  norm := norm1171
  time := time1171
  geometry := ⟨(63/100),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1171_valid : cell1171.Valid where
  arc := arc100_valid
  norm := norm1171_valid
  time := time1171_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1172 : CellCertificate := {
  arc := arc101
  norm := norm1172
  time := time1172
  geometry := ⟨(16/25),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1172_valid : cell1172.Valid where
  arc := arc101_valid
  norm := norm1172_valid
  time := time1172_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1173 : CellCertificate := {
  arc := arc102
  norm := norm1173
  time := time1173
  geometry := ⟨(33/50),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1173_valid : cell1173.Valid where
  arc := arc102_valid
  norm := norm1173_valid
  time := time1173_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1174 : CellCertificate := {
  arc := arc104
  norm := norm1174
  time := time1174
  geometry := ⟨(17/25),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1174_valid : cell1174.Valid where
  arc := arc104_valid
  norm := norm1174_valid
  time := time1174_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1175 : CellCertificate := {
  arc := arc105
  norm := norm1175
  time := time1175
  geometry := ⟨(37/50),(170739/200000),(472153/500000),(427243/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1175_valid : cell1175.Valid where
  arc := arc105_valid
  norm := norm1175_valid
  time := time1175_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1176 : CellCertificate := {
  arc := arc106
  norm := norm1176
  time := time1176
  geometry := ⟨(4/5),(170739/200000),(472153/500000),(427243/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1176_valid : cell1176.Valid where
  arc := arc106_valid
  norm := norm1176_valid
  time := time1176_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1177 : CellCertificate := {
  arc := arc107
  norm := norm1177
  time := time1177
  geometry := ⟨1,(69/100),(465263/500000),(858173/1000000)⟩
  tangent := ⟨140390,35496,101125⟩
}
theorem cell1177_valid : cell1177.Valid where
  arc := arc107_valid
  norm := norm1177_valid
  time := time1177_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1178 : CellCertificate := {
  arc := arc000
  norm := norm1178
  time := time1178
  geometry := ⟨(41/200),(8253/15625),(19293/20000),(214159/250000)⟩
  tangent := ⟨124018,27429,109727⟩
}
theorem cell1178_valid : cell1178.Valid where
  arc := arc000_valid
  norm := norm1178_valid
  time := time1178_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1179 : CellCertificate := {
  arc := arc004
  norm := norm1179
  time := time1179
  geometry := ⟨(123/400),(8253/15625),(19293/20000),(214159/250000)⟩
  tangent := ⟨124018,27429,109727⟩
}
theorem cell1179_valid : cell1179.Valid where
  arc := arc004_valid
  norm := norm1179_valid
  time := time1179_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
