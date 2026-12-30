module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch143
import all Strichartz.RadialEndpoint30NormBatch143
public import Strichartz.RadialAssembly30TimeBatch143
import all Strichartz.RadialAssembly30TimeBatch143

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1430 : CellCertificate := {
  arc := arc104
  norm := norm1430
  time := time1430
  geometry := ⟨(17/25),(806317/1000000),(946517/1000000),(431751/500000)⟩
  tangent := ⟨133639,32097,104480⟩
}
theorem cell1430_valid : cell1430.Valid where
  arc := arc104_valid
  norm := norm1430_valid
  time := time1430_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1431 : CellCertificate := {
  arc := arc105
  norm := norm1431
  time := time1431
  geometry := ⟨(4/5),(212213/250000),(936509/1000000),(862191/1000000)⟩
  tangent := ⟨133640,32097,104481⟩
}
theorem cell1431_valid : cell1431.Valid where
  arc := arc105_valid
  norm := norm1431_valid
  time := time1431_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1432 : CellCertificate := {
  arc := arc107
  norm := norm1432
  time := time1432
  geometry := ⟨1,(69/100),(463589/500000),(852363/1000000)⟩
  tangent := ⟨127809,29242,107588⟩
}
theorem cell1432_valid : cell1432.Valid where
  arc := arc107_valid
  norm := norm1432_valid
  time := time1432_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1433 : CellCertificate := {
  arc := arc000
  norm := norm1433
  time := time1433
  geometry := ⟨(41/200),(552841/1000000),(240727/250000),(173301/200000)⟩
  tangent := ⟨122503,26717,110605⟩
}
theorem cell1433_valid : cell1433.Valid where
  arc := arc000_valid
  norm := norm1433_valid
  time := time1433_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1434 : CellCertificate := {
  arc := arc004
  norm := norm1434
  time := time1434
  geometry := ⟨(123/400),(552841/1000000),(240727/250000),(173301/200000)⟩
  tangent := ⟨122503,26717,110605⟩
}
theorem cell1434_valid : cell1434.Valid where
  arc := arc004_valid
  norm := norm1434_valid
  time := time1434_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1435 : CellCertificate := {
  arc := arc005
  norm := norm1435
  time := time1435
  geometry := ⟨(287/800),(552841/1000000),(240727/250000),(173301/200000)⟩
  tangent := ⟨122503,26717,110605⟩
}
theorem cell1435_valid : cell1435.Valid where
  arc := arc005_valid
  norm := norm1435_valid
  time := time1435_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1436 : CellCertificate := {
  arc := arc006
  norm := norm1436
  time := time1436
  geometry := ⟨(41/100),(552841/1000000),(240727/250000),(173301/200000)⟩
  tangent := ⟨122503,26717,110605⟩
}
theorem cell1436_valid : cell1436.Valid where
  arc := arc006_valid
  norm := norm1436_valid
  time := time1436_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1437 : CellCertificate := {
  arc := arc009
  norm := norm1437
  time := time1437
  geometry := ⟨(87/200),(624739/1000000),(961069/1000000),(174537/200000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1437_valid : cell1437.Valid where
  arc := arc009_valid
  norm := norm1437_valid
  time := time1437_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1438 : CellCertificate := {
  arc := arc012
  norm := norm1438
  time := time1438
  geometry := ⟨(179/400),(624739/1000000),(961069/1000000),(174537/200000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1438_valid : cell1438.Valid where
  arc := arc012_valid
  norm := norm1438_valid
  time := time1438_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1439 : CellCertificate := {
  arc := arc014
  norm := norm1439
  time := time1439
  geometry := ⟨(23/50),(624739/1000000),(961069/1000000),(174537/200000)⟩
  tangent := ⟨127799,29237,107594⟩
}
theorem cell1439_valid : cell1439.Valid where
  arc := arc014_valid
  norm := norm1439_valid
  time := time1439_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
