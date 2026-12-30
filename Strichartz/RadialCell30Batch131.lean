module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch131
import all Strichartz.RadialEndpoint30NormBatch131
public import Strichartz.RadialAssembly30TimeBatch131
import all Strichartz.RadialAssembly30TimeBatch131

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1310 : CellCertificate := {
  arc := arc037
  norm := norm1310
  time := time1310
  geometry := ⟨(21/40),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1310_valid : cell1310.Valid where
  arc := arc037_valid
  norm := norm1310_valid
  time := time1310_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1311 : CellCertificate := {
  arc := arc039
  norm := norm1311
  time := time1311
  geometry := ⟨(17/32),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1311_valid : cell1311.Valid where
  arc := arc039_valid
  norm := norm1311_valid
  time := time1311_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1312 : CellCertificate := {
  arc := arc043
  norm := norm1312
  time := time1312
  geometry := ⟨(43/80),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1312_valid : cell1312.Valid where
  arc := arc043_valid
  norm := norm1312_valid
  time := time1312_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1313 : CellCertificate := {
  arc := arc047
  norm := norm1313
  time := time1313
  geometry := ⟨(27031/50000),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1313_valid : cell1313.Valid where
  arc := arc047_valid
  norm := norm1313_valid
  time := time1313_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1314 : CellCertificate := {
  arc := arc049
  norm := norm1314
  time := time1314
  geometry := ⟨(87/160),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1314_valid : cell1314.Valid where
  arc := arc049_valid
  norm := norm1314_valid
  time := time1314_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1315 : CellCertificate := {
  arc := arc053
  norm := norm1315
  time := time1315
  geometry := ⟨(54687/100000),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1315_valid : cell1315.Valid where
  arc := arc053_valid
  norm := norm1315_valid
  time := time1315_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1316 : CellCertificate := {
  arc := arc059
  norm := norm1316
  time := time1316
  geometry := ⟨(11/20),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1316_valid : cell1316.Valid where
  arc := arc059_valid
  norm := norm1316_valid
  time := time1316_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1317 : CellCertificate := {
  arc := arc069
  norm := norm1317
  time := time1317
  geometry := ⟨(89/160),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1317_valid : cell1317.Valid where
  arc := arc069_valid
  norm := norm1317_valid
  time := time1317_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1318 : CellCertificate := {
  arc := arc078
  norm := norm1318
  time := time1318
  geometry := ⟨(9/16),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1318_valid : cell1318.Valid where
  arc := arc078_valid
  norm := norm1318_valid
  time := time1318_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1319 : CellCertificate := {
  arc := arc082
  norm := norm1319
  time := time1319
  geometry := ⟨(91/160),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1319_valid : cell1319.Valid where
  arc := arc082_valid
  norm := norm1319_valid
  time := time1319_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
