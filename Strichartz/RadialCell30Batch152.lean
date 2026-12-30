module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch152
import all Strichartz.RadialEndpoint30NormBatch152
public import Strichartz.RadialAssembly30TimeBatch152
import all Strichartz.RadialAssembly30TimeBatch152

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1520 : CellCertificate := {
  arc := arc100
  norm := norm1520
  time := time1520
  geometry := ⟨(16/25),(202393/250000),(946229/1000000),(433577/500000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1520_valid : cell1520.Valid where
  arc := arc100_valid
  norm := norm1520_valid
  time := time1520_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1521 : CellCertificate := {
  arc := arc102
  norm := norm1521
  time := time1521
  geometry := ⟨(17/25),(202393/250000),(946229/1000000),(433577/500000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1521_valid : cell1521.Valid where
  arc := arc102_valid
  norm := norm1521_valid
  time := time1521_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1522 : CellCertificate := {
  arc := arc105
  norm := norm1522
  time := time1522
  geometry := ⟨(4/5),(425201/500000),(468091/500000),(865991/1000000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1522_valid : cell1522.Valid where
  arc := arc105_valid
  norm := norm1522_valid
  time := time1522_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1523 : CellCertificate := {
  arc := arc107
  norm := norm1523
  time := time1523
  geometry := ⟨1,(69/100),(185533/200000),(427173/500000)⟩
  tangent := ⟨131669,31123,105508⟩
}
theorem cell1523_valid : cell1523.Valid where
  arc := arc107_valid
  norm := norm1523_valid
  time := time1523_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1524 : CellCertificate := {
  arc := arc000
  norm := norm1524
  time := time1524
  geometry := ⟨(41/400),(559019/1000000),(96347/100000),(217199/250000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1524_valid : cell1524.Valid where
  arc := arc000_valid
  norm := norm1524_valid
  time := time1524_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1525 : CellCertificate := {
  arc := arc003
  norm := norm1525
  time := time1525
  geometry := ⟨(41/200),(559019/1000000),(96347/100000),(217199/250000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1525_valid : cell1525.Valid where
  arc := arc003_valid
  norm := norm1525_valid
  time := time1525_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1526 : CellCertificate := {
  arc := arc004
  norm := norm1526
  time := time1526
  geometry := ⟨(123/400),(559019/1000000),(96347/100000),(217199/250000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1526_valid : cell1526.Valid where
  arc := arc004_valid
  norm := norm1526_valid
  time := time1526_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1527 : CellCertificate := {
  arc := arc005
  norm := norm1527
  time := time1527
  geometry := ⟨(287/800),(559019/1000000),(96347/100000),(217199/250000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1527_valid : cell1527.Valid where
  arc := arc005_valid
  norm := norm1527_valid
  time := time1527_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1528 : CellCertificate := {
  arc := arc006
  norm := norm1528
  time := time1528
  geometry := ⟨(41/100),(559019/1000000),(96347/100000),(217199/250000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1528_valid : cell1528.Valid where
  arc := arc006_valid
  norm := norm1528_valid
  time := time1528_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1529 : CellCertificate := {
  arc := arc009
  norm := norm1529
  time := time1529
  geometry := ⟨(87/200),(63179/100000),(961469/1000000),(175007/200000)⟩
  tangent := ⟨131671,31124,105507⟩
}
theorem cell1529_valid : cell1529.Valid where
  arc := arc009_valid
  norm := norm1529_valid
  time := time1529_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
