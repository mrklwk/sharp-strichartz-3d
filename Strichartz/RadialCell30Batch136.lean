module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch136
import all Strichartz.RadialEndpoint30NormBatch136
public import Strichartz.RadialAssembly30TimeBatch136
import all Strichartz.RadialAssembly30TimeBatch136

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1360 : CellCertificate := {
  arc := arc089
  norm := norm1360
  time := time1360
  geometry := ⟨(47/80),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1360_valid : cell1360.Valid where
  arc := arc089_valid
  norm := norm1360_valid
  time := time1360_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1361 : CellCertificate := {
  arc := arc091
  norm := norm1361
  time := time1361
  geometry := ⟨(19/32),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1361_valid : cell1361.Valid where
  arc := arc091_valid
  norm := norm1361_valid
  time := time1361_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1362 : CellCertificate := {
  arc := arc093
  norm := norm1362
  time := time1362
  geometry := ⟨(3/5),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1362_valid : cell1362.Valid where
  arc := arc093_valid
  norm := norm1362_valid
  time := time1362_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1363 : CellCertificate := {
  arc := arc095
  norm := norm1363
  time := time1363
  geometry := ⟨(31/50),(3217/4000),(473371/500000),(215261/250000)⟩
  tangent := ⟨131663,31120,105511⟩
}
theorem cell1363_valid : cell1363.Valid where
  arc := arc095_valid
  norm := norm1363_valid
  time := time1363_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1364 : CellCertificate := {
  arc := arc100
  norm := norm1364
  time := time1364
  geometry := ⟨(16/25),(3217/4000),(473371/500000),(215261/250000)⟩
  tangent := ⟨131663,31120,105511⟩
}
theorem cell1364_valid : cell1364.Valid where
  arc := arc100_valid
  norm := norm1364_valid
  time := time1364_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1365 : CellCertificate := {
  arc := arc102
  norm := norm1365
  time := time1365
  geometry := ⟨(33/50),(3217/4000),(473371/500000),(215261/250000)⟩
  tangent := ⟨131663,31120,105511⟩
}
theorem cell1365_valid : cell1365.Valid where
  arc := arc102_valid
  norm := norm1365_valid
  time := time1365_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1366 : CellCertificate := {
  arc := arc104
  norm := norm1366
  time := time1366
  geometry := ⟨(17/25),(3217/4000),(473371/500000),(215261/250000)⟩
  tangent := ⟨131663,31120,105511⟩
}
theorem cell1366_valid : cell1366.Valid where
  arc := arc104_valid
  norm := norm1366_valid
  time := time1366_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1367 : CellCertificate := {
  arc := arc105
  norm := norm1367
  time := time1367
  geometry := ⟨(37/50),(847381/1000000),(117097/125000),(429817/500000)⟩
  tangent := ⟨129737,30177,106538⟩
}
theorem cell1367_valid : cell1367.Valid where
  arc := arc105_valid
  norm := norm1367_valid
  time := time1367_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1368 : CellCertificate := {
  arc := arc106
  norm := norm1368
  time := time1368
  geometry := ⟨(4/5),(847381/1000000),(117097/125000),(429817/500000)⟩
  tangent := ⟨129737,30177,106538⟩
}
theorem cell1368_valid : cell1368.Valid where
  arc := arc106_valid
  norm := norm1368_valid
  time := time1368_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1369 : CellCertificate := {
  arc := arc107
  norm := norm1369
  time := time1369
  geometry := ⟨1,(69/100),(926903/1000000),(425491/500000)⟩
  tangent := ⟨125893,28321,108657⟩
}
theorem cell1369_valid : cell1369.Valid where
  arc := arc107_valid
  norm := norm1369_valid
  time := time1369_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
