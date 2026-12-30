module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch126
import all Strichartz.RadialEndpoint30NormBatch126
public import Strichartz.RadialAssembly30TimeBatch126
import all Strichartz.RadialAssembly30TimeBatch126

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1260 : CellCertificate := {
  arc := arc019
  norm := norm1260
  time := time1260
  geometry := ⟨(12/25),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1260_valid : cell1260.Valid where
  arc := arc019_valid
  norm := norm1260_valid
  time := time1260_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1261 : CellCertificate := {
  arc := arc021
  norm := norm1261
  time := time1261
  geometry := ⟨(97/200),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1261_valid : cell1261.Valid where
  arc := arc021_valid
  norm := norm1261_valid
  time := time1261_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1262 : CellCertificate := {
  arc := arc022
  norm := norm1262
  time := time1262
  geometry := ⟨(49/100),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1262_valid : cell1262.Valid where
  arc := arc022_valid
  norm := norm1262_valid
  time := time1262_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1263 : CellCertificate := {
  arc := arc023
  norm := norm1263
  time := time1263
  geometry := ⟨(99/200),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1263_valid : cell1263.Valid where
  arc := arc023_valid
  norm := norm1263_valid
  time := time1263_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1264 : CellCertificate := {
  arc := arc025
  norm := norm1264
  time := time1264
  geometry := ⟨(1/2),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1264_valid : cell1264.Valid where
  arc := arc025_valid
  norm := norm1264_valid
  time := time1264_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1265 : CellCertificate := {
  arc := arc027
  norm := norm1265
  time := time1265
  geometry := ⟨(6289/12500),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1265_valid : cell1265.Valid where
  arc := arc027_valid
  norm := norm1265_valid
  time := time1265_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1266 : CellCertificate := {
  arc := arc029
  norm := norm1266
  time := time1266
  geometry := ⟨(81/160),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1266_valid : cell1266.Valid where
  arc := arc029_valid
  norm := norm1266_valid
  time := time1266_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1267 : CellCertificate := {
  arc := arc031
  norm := norm1267
  time := time1267
  geometry := ⟨(50937/100000),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1267_valid : cell1267.Valid where
  arc := arc031_valid
  norm := norm1267_valid
  time := time1267_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1268 : CellCertificate := {
  arc := arc033
  norm := norm1268
  time := time1268
  geometry := ⟨(41/80),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1268_valid : cell1268.Valid where
  arc := arc033_valid
  norm := norm1268_valid
  time := time1268_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1269 : CellCertificate := {
  arc := arc035
  norm := norm1269
  time := time1269
  geometry := ⟨(83/160),(749943/1000000),(955071/1000000),(216947/250000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell1269_valid : cell1269.Valid where
  arc := arc035_valid
  norm := norm1269_valid
  time := time1269_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
