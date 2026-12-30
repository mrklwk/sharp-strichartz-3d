module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch146
import all Strichartz.RadialEndpoint30NormBatch146
public import Strichartz.RadialAssembly30TimeBatch146
import all Strichartz.RadialAssembly30TimeBatch146

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1460 : CellCertificate := {
  arc := arc102
  norm := norm1460
  time := time1460
  geometry := ⟨(33/50),(403749/500000),(946417/1000000),(216163/250000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1460_valid : cell1460.Valid where
  arc := arc102_valid
  norm := norm1460_valid
  time := time1460_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1461 : CellCertificate := {
  arc := arc104
  norm := norm1461
  time := time1461
  geometry := ⟨(17/25),(403749/500000),(946417/1000000),(216163/250000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1461_valid : cell1461.Valid where
  arc := arc104_valid
  norm := norm1461_valid
  time := time1461_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1462 : CellCertificate := {
  arc := arc105
  norm := norm1462
  time := time1462
  geometry := ⟨(4/5),(849619/1000000),(234097/250000),(431737/500000)⟩
  tangent := ⟨135634,33091,103464⟩
}
theorem cell1462_valid : cell1462.Valid where
  arc := arc105_valid
  norm := norm1462_valid
  time := time1462_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1463 : CellCertificate := {
  arc := arc107
  norm := norm1463
  time := time1463
  geometry := ⟨1,(69/100),(115927/125000),(170559/200000)⟩
  tangent := ⟨129721,30169,106547⟩
}
theorem cell1463_valid : cell1463.Valid where
  arc := arc107_valid
  norm := norm1463_valid
  time := time1463_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1464 : CellCertificate := {
  arc := arc000
  norm := norm1464
  time := time1464
  geometry := ⟨(41/200),(554757/1000000),(48151/50000),(867283/1000000)⟩
  tangent := ⟨124022,27431,109724⟩
}
theorem cell1464_valid : cell1464.Valid where
  arc := arc000_valid
  norm := norm1464_valid
  time := time1464_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1465 : CellCertificate := {
  arc := arc004
  norm := norm1465
  time := time1465
  geometry := ⟨(123/400),(554757/1000000),(48151/50000),(867283/1000000)⟩
  tangent := ⟨124022,27431,109724⟩
}
theorem cell1465_valid : cell1465.Valid where
  arc := arc004_valid
  norm := norm1465_valid
  time := time1465_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1466 : CellCertificate := {
  arc := arc005
  norm := norm1466
  time := time1466
  geometry := ⟨(287/800),(554757/1000000),(48151/50000),(867283/1000000)⟩
  tangent := ⟨124022,27431,109724⟩
}
theorem cell1466_valid : cell1466.Valid where
  arc := arc005_valid
  norm := norm1466_valid
  time := time1466_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1467 : CellCertificate := {
  arc := arc006
  norm := norm1467
  time := time1467
  geometry := ⟨(41/100),(554757/1000000),(48151/50000),(867283/1000000)⟩
  tangent := ⟨124022,27431,109724⟩
}
theorem cell1467_valid : cell1467.Valid where
  arc := arc006_valid
  norm := norm1467_valid
  time := time1467_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1468 : CellCertificate := {
  arc := arc009
  norm := norm1468
  time := time1468
  geometry := ⟨(87/200),(156679/250000),(961307/1000000),(873133/1000000)⟩
  tangent := ⟨129725,30171,106545⟩
}
theorem cell1468_valid : cell1468.Valid where
  arc := arc009_valid
  norm := norm1468_valid
  time := time1468_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1469 : CellCertificate := {
  arc := arc012
  norm := norm1469
  time := time1469
  geometry := ⟨(179/400),(156679/250000),(961307/1000000),(873133/1000000)⟩
  tangent := ⟨129725,30171,106545⟩
}
theorem cell1469_valid : cell1469.Valid where
  arc := arc012_valid
  norm := norm1469_valid
  time := time1469_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
