module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch142
import all Strichartz.RadialEndpoint30NormBatch142
public import Strichartz.RadialAssembly30TimeBatch142
import all Strichartz.RadialAssembly30TimeBatch142

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1420 : CellCertificate := {
  arc := arc047
  norm := norm1420
  time := time1420
  geometry := ⟨(87/160),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1420_valid : cell1420.Valid where
  arc := arc047_valid
  norm := norm1420_valid
  time := time1420_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1421 : CellCertificate := {
  arc := arc053
  norm := norm1421
  time := time1421
  geometry := ⟨(11/20),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1421_valid : cell1421.Valid where
  arc := arc053_valid
  norm := norm1421_valid
  time := time1421_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1422 : CellCertificate := {
  arc := arc069
  norm := norm1422
  time := time1422
  geometry := ⟨(89/160),(779137/1000000),(951769/1000000),(867309/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1422_valid : cell1422.Valid where
  arc := arc069_valid
  norm := norm1422_valid
  time := time1422_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1423 : CellCertificate := {
  arc := arc078
  norm := norm1423
  time := time1423
  geometry := ⟨(9/16),(779137/1000000),(951769/1000000),(867309/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1423_valid : cell1423.Valid where
  arc := arc078_valid
  norm := norm1423_valid
  time := time1423_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1424 : CellCertificate := {
  arc := arc082
  norm := norm1424
  time := time1424
  geometry := ⟨(23/40),(779137/1000000),(951769/1000000),(867309/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1424_valid : cell1424.Valid where
  arc := arc082_valid
  norm := norm1424_valid
  time := time1424_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1425 : CellCertificate := {
  arc := arc087
  norm := norm1425
  time := time1425
  geometry := ⟨(47/80),(779137/1000000),(951769/1000000),(867309/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1425_valid : cell1425.Valid where
  arc := arc087_valid
  norm := norm1425_valid
  time := time1425_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1426 : CellCertificate := {
  arc := arc091
  norm := norm1426
  time := time1426
  geometry := ⟨(3/5),(779137/1000000),(951769/1000000),(867309/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1426_valid : cell1426.Valid where
  arc := arc091_valid
  norm := norm1426_valid
  time := time1426_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1427 : CellCertificate := {
  arc := arc095
  norm := norm1427
  time := time1427
  geometry := ⟨(31/50),(806317/1000000),(946517/1000000),(431751/500000)⟩
  tangent := ⟨133639,32097,104480⟩
}
theorem cell1427_valid : cell1427.Valid where
  arc := arc095_valid
  norm := norm1427_valid
  time := time1427_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1428 : CellCertificate := {
  arc := arc100
  norm := norm1428
  time := time1428
  geometry := ⟨(16/25),(806317/1000000),(946517/1000000),(431751/500000)⟩
  tangent := ⟨133639,32097,104480⟩
}
theorem cell1428_valid : cell1428.Valid where
  arc := arc100_valid
  norm := norm1428_valid
  time := time1428_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1429 : CellCertificate := {
  arc := arc102
  norm := norm1429
  time := time1429
  geometry := ⟨(33/50),(806317/1000000),(946517/1000000),(431751/500000)⟩
  tangent := ⟨133639,32097,104480⟩
}
theorem cell1429_valid : cell1429.Valid where
  arc := arc102_valid
  norm := norm1429_valid
  time := time1429_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
