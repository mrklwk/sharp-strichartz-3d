module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch132
import all Strichartz.RadialEndpoint30NormBatch132
public import Strichartz.RadialAssembly30TimeBatch132
import all Strichartz.RadialAssembly30TimeBatch132

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1320 : CellCertificate := {
  arc := arc085
  norm := norm1320
  time := time1320
  geometry := ⟨(23/40),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1320_valid : cell1320.Valid where
  arc := arc085_valid
  norm := norm1320_valid
  time := time1320_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1321 : CellCertificate := {
  arc := arc087
  norm := norm1321
  time := time1321
  geometry := ⟨(93/160),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1321_valid : cell1321.Valid where
  arc := arc087_valid
  norm := norm1321_valid
  time := time1321_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1322 : CellCertificate := {
  arc := arc089
  norm := norm1322
  time := time1322
  geometry := ⟨(47/80),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1322_valid : cell1322.Valid where
  arc := arc089_valid
  norm := norm1322_valid
  time := time1322_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1323 : CellCertificate := {
  arc := arc091
  norm := norm1323
  time := time1323
  geometry := ⟨(19/32),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1323_valid : cell1323.Valid where
  arc := arc091_valid
  norm := norm1323_valid
  time := time1323_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1324 : CellCertificate := {
  arc := arc093
  norm := norm1324
  time := time1324
  geometry := ⟨(3/5),(24239/31250),(952029/1000000),(863777/1000000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1324_valid : cell1324.Valid where
  arc := arc093_valid
  norm := norm1324_valid
  time := time1324_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1325 : CellCertificate := {
  arc := arc095
  norm := norm1325
  time := time1325
  geometry := ⟨(61/100),(160649/200000),(236711/250000),(429887/500000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1325_valid : cell1325.Valid where
  arc := arc095_valid
  norm := norm1325_valid
  time := time1325_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1326 : CellCertificate := {
  arc := arc098
  norm := norm1326
  time := time1326
  geometry := ⟨(31/50),(160649/200000),(236711/250000),(429887/500000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1326_valid : cell1326.Valid where
  arc := arc098_valid
  norm := norm1326_valid
  time := time1326_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1327 : CellCertificate := {
  arc := arc100
  norm := norm1327
  time := time1327
  geometry := ⟨(16/25),(160649/200000),(236711/250000),(429887/500000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1327_valid : cell1327.Valid where
  arc := arc100_valid
  norm := norm1327_valid
  time := time1327_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1328 : CellCertificate := {
  arc := arc102
  norm := norm1328
  time := time1328
  geometry := ⟨(33/50),(160649/200000),(236711/250000),(429887/500000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1328_valid : cell1328.Valid where
  arc := arc102_valid
  norm := norm1328_valid
  time := time1328_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1329 : CellCertificate := {
  arc := arc104
  norm := norm1329
  time := time1329
  geometry := ⟨(17/25),(160649/200000),(236711/250000),(429887/500000)⟩
  tangent := ⟨129716,30167,106549⟩
}
theorem cell1329_valid : cell1329.Valid where
  arc := arc104_valid
  norm := norm1329_valid
  time := time1329_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
