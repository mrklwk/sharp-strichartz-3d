module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch127
import all Strichartz.RadialEndpoint30NormBatch127
public import Strichartz.RadialAssembly30TimeBatch127
import all Strichartz.RadialAssembly30TimeBatch127

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1270 : CellCertificate := {
  arc := arc037
  norm := norm1270
  time := time1270
  geometry := ⟨(21/40),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1270_valid : cell1270.Valid where
  arc := arc037_valid
  norm := norm1270_valid
  time := time1270_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1271 : CellCertificate := {
  arc := arc039
  norm := norm1271
  time := time1271
  geometry := ⟨(17/32),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1271_valid : cell1271.Valid where
  arc := arc039_valid
  norm := norm1271_valid
  time := time1271_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1272 : CellCertificate := {
  arc := arc043
  norm := norm1272
  time := time1272
  geometry := ⟨(53437/100000),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1272_valid : cell1272.Valid where
  arc := arc043_valid
  norm := norm1272_valid
  time := time1272_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1273 : CellCertificate := {
  arc := arc045
  norm := norm1273
  time := time1273
  geometry := ⟨(43/80),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1273_valid : cell1273.Valid where
  arc := arc045_valid
  norm := norm1273_valid
  time := time1273_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1274 : CellCertificate := {
  arc := arc047
  norm := norm1274
  time := time1274
  geometry := ⟨(27031/50000),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1274_valid : cell1274.Valid where
  arc := arc047_valid
  norm := norm1274_valid
  time := time1274_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1275 : CellCertificate := {
  arc := arc049
  norm := norm1275
  time := time1275
  geometry := ⟨(87/160),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1275_valid : cell1275.Valid where
  arc := arc049_valid
  norm := norm1275_valid
  time := time1275_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1276 : CellCertificate := {
  arc := arc053
  norm := norm1276
  time := time1276
  geometry := ⟨(54687/100000),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1276_valid : cell1276.Valid where
  arc := arc053_valid
  norm := norm1276_valid
  time := time1276_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1277 : CellCertificate := {
  arc := arc059
  norm := norm1277
  time := time1277
  geometry := ⟨(11/20),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1277_valid : cell1277.Valid where
  arc := arc059_valid
  norm := norm1277_valid
  time := time1277_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1278 : CellCertificate := {
  arc := arc069
  norm := norm1278
  time := time1278
  geometry := ⟨(89/160),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1278_valid : cell1278.Valid where
  arc := arc069_valid
  norm := norm1278_valid
  time := time1278_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1279 : CellCertificate := {
  arc := arc078
  norm := norm1279
  time := time1279
  geometry := ⟨(9/16),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1279_valid : cell1279.Valid where
  arc := arc078_valid
  norm := norm1279_valid
  time := time1279_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
