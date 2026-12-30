module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch128
import all Strichartz.RadialEndpoint30NormBatch128
public import Strichartz.RadialAssembly30TimeBatch128
import all Strichartz.RadialAssembly30TimeBatch128

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1280 : CellCertificate := {
  arc := arc082
  norm := norm1280
  time := time1280
  geometry := ⟨(91/160),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1280_valid : cell1280.Valid where
  arc := arc082_valid
  norm := norm1280_valid
  time := time1280_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1281 : CellCertificate := {
  arc := arc085
  norm := norm1281
  time := time1281
  geometry := ⟨(23/40),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1281_valid : cell1281.Valid where
  arc := arc085_valid
  norm := norm1281_valid
  time := time1281_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1282 : CellCertificate := {
  arc := arc087
  norm := norm1282
  time := time1282
  geometry := ⟨(93/160),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1282_valid : cell1282.Valid where
  arc := arc087_valid
  norm := norm1282_valid
  time := time1282_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1283 : CellCertificate := {
  arc := arc089
  norm := norm1283
  time := time1283
  geometry := ⟨(47/80),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1283_valid : cell1283.Valid where
  arc := arc089_valid
  norm := norm1283_valid
  time := time1283_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1284 : CellCertificate := {
  arc := arc091
  norm := norm1284
  time := time1284
  geometry := ⟨(19/32),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1284_valid : cell1284.Valid where
  arc := arc091_valid
  norm := norm1284_valid
  time := time1284_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1285 : CellCertificate := {
  arc := arc093
  norm := norm1285
  time := time1285
  geometry := ⟨(3/5),(774409/1000000),(952129/1000000),(34507/40000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1285_valid : cell1285.Valid where
  arc := arc093_valid
  norm := norm1285_valid
  time := time1285_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1286 : CellCertificate := {
  arc := arc095
  norm := norm1286
  time := time1286
  geometry := ⟨(61/100),(802313/1000000),(473481/500000),(4293/5000)⟩
  tangent := ⟨127805,29240,107590⟩
}
theorem cell1286_valid : cell1286.Valid where
  arc := arc095_valid
  norm := norm1286_valid
  time := time1286_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1287 : CellCertificate := {
  arc := arc098
  norm := norm1287
  time := time1287
  geometry := ⟨(31/50),(802313/1000000),(473481/500000),(4293/5000)⟩
  tangent := ⟨127805,29240,107590⟩
}
theorem cell1287_valid : cell1287.Valid where
  arc := arc098_valid
  norm := norm1287_valid
  time := time1287_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1288 : CellCertificate := {
  arc := arc100
  norm := norm1288
  time := time1288
  geometry := ⟨(16/25),(802313/1000000),(473481/500000),(4293/5000)⟩
  tangent := ⟨127805,29240,107590⟩
}
theorem cell1288_valid : cell1288.Valid where
  arc := arc100_valid
  norm := norm1288_valid
  time := time1288_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1289 : CellCertificate := {
  arc := arc102
  norm := norm1289
  time := time1289
  geometry := ⟨(33/50),(802313/1000000),(473481/500000),(4293/5000)⟩
  tangent := ⟨127805,29240,107590⟩
}
theorem cell1289_valid : cell1289.Valid where
  arc := arc102_valid
  norm := norm1289_valid
  time := time1289_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
