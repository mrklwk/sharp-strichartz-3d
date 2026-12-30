module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch149
import all Strichartz.RadialEndpoint30NormBatch149
public import Strichartz.RadialAssembly30TimeBatch149
import all Strichartz.RadialAssembly30TimeBatch149

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1490 : CellCertificate := {
  arc := arc100
  norm := norm1490
  time := time1490
  geometry := ⟨(16/25),(404281/500000),(189261/200000),(173193/200000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1490_valid : cell1490.Valid where
  arc := arc100_valid
  norm := norm1490_valid
  time := time1490_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1491 : CellCertificate := {
  arc := arc102
  norm := norm1491
  time := time1491
  geometry := ⟨(17/25),(404281/500000),(189261/200000),(173193/200000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1491_valid : cell1491.Valid where
  arc := arc102_valid
  norm := norm1491_valid
  time := time1491_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1492 : CellCertificate := {
  arc := arc105
  norm := norm1492
  time := time1492
  geometry := ⟨(4/5),(850383/1000000),(936143/1000000),(173021/200000)⟩
  tangent := ⟨136463,33509,103044⟩
}
theorem cell1492_valid : cell1492.Valid where
  arc := arc105_valid
  norm := norm1492_valid
  time := time1492_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1493 : CellCertificate := {
  arc := arc107
  norm := norm1493
  time := time1493
  geometry := ⟨1,(69/100),(463743/500000),(426847/500000)⟩
  tangent := ⟨130257,30432,106256⟩
}
theorem cell1493_valid : cell1493.Valid where
  arc := arc107_valid
  norm := norm1493_valid
  time := time1493_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1494 : CellCertificate := {
  arc := arc000
  norm := norm1494
  time := time1494
  geometry := ⟨(41/400),(278513/500000),(120407/125000),(216969/250000)⟩
  tangent := ⟨125891,28320,108658⟩
}
theorem cell1494_valid : cell1494.Valid where
  arc := arc000_valid
  norm := norm1494_valid
  time := time1494_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1495 : CellCertificate := {
  arc := arc003
  norm := norm1495
  time := time1495
  geometry := ⟨(41/200),(278513/500000),(120407/125000),(216969/250000)⟩
  tangent := ⟨125891,28320,108658⟩
}
theorem cell1495_valid : cell1495.Valid where
  arc := arc003_valid
  norm := norm1495_valid
  time := time1495_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1496 : CellCertificate := {
  arc := arc004
  norm := norm1496
  time := time1496
  geometry := ⟨(123/400),(278513/500000),(120407/125000),(216969/250000)⟩
  tangent := ⟨125891,28320,108658⟩
}
theorem cell1496_valid : cell1496.Valid where
  arc := arc004_valid
  norm := norm1496_valid
  time := time1496_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1497 : CellCertificate := {
  arc := arc005
  norm := norm1497
  time := time1497
  geometry := ⟨(287/800),(278513/500000),(120407/125000),(216969/250000)⟩
  tangent := ⟨125891,28320,108658⟩
}
theorem cell1497_valid : cell1497.Valid where
  arc := arc005_valid
  norm := norm1497_valid
  time := time1497_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1498 : CellCertificate := {
  arc := arc006
  norm := norm1498
  time := time1498
  geometry := ⟨(41/100),(278513/500000),(120407/125000),(216969/250000)⟩
  tangent := ⟨125891,28320,108658⟩
}
theorem cell1498_valid : cell1498.Valid where
  arc := arc006_valid
  norm := norm1498_valid
  time := time1498_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1499 : CellCertificate := {
  arc := arc009
  norm := norm1499
  time := time1499
  geometry := ⟨(87/200),(125877/200000),(961583/1000000),(873677/1000000)⟩
  tangent := ⟨131667,31122,105509⟩
}
theorem cell1499_valid : cell1499.Valid where
  arc := arc009_valid
  norm := norm1499_valid
  time := time1499_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
