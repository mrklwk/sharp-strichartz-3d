module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch158
import all Strichartz.RadialEndpoint30NormBatch158
public import Strichartz.RadialAssembly30TimeBatch158
import all Strichartz.RadialAssembly30TimeBatch158

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1580 : CellCertificate := {
  arc := arc100
  norm := norm1580
  time := time1580
  geometry := ⟨(16/25),(101447/125000),(946007/1000000),(108723/125000)⟩
  tangent := ⟨141777,36203,100469⟩
}
theorem cell1580_valid : cell1580.Valid where
  arc := arc100_valid
  norm := norm1580_valid
  time := time1580_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1581 : CellCertificate := {
  arc := arc102
  norm := norm1581
  time := time1581
  geometry := ⟨(17/25),(101447/125000),(946007/1000000),(108723/125000)⟩
  tangent := ⟨141777,36203,100469⟩
}
theorem cell1581_valid : cell1581.Valid where
  arc := arc102_valid
  norm := norm1581_valid
  time := time1581_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1582 : CellCertificate := {
  arc := arc105
  norm := norm1582
  time := time1582
  geometry := ⟨(4/5),(425963/500000),(234103/250000),(867603/1000000)⟩
  tangent := ⟨140052,35323,101288⟩
}
theorem cell1582_valid : cell1582.Valid where
  arc := arc105_valid
  norm := norm1582_valid
  time := time1582_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1583 : CellCertificate := {
  arc := arc107
  norm := norm1583
  time := time1583
  geometry := ⟨1,(69/100),(464057/500000),(53463/62500)⟩
  tangent := ⟨135332,32941,103615⟩
}
theorem cell1583_valid : cell1583.Valid where
  arc := arc107_valid
  norm := norm1583_valid
  time := time1583_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1584 : CellCertificate := {
  arc := arc000
  norm := norm1584
  time := time1584
  geometry := ⟨(41/400),(563629/1000000),(481763/500000),(870927/1000000)⟩
  tangent := ⟨129720,30169,106546⟩
}
theorem cell1584_valid : cell1584.Valid where
  arc := arc000_valid
  norm := norm1584_valid
  time := time1584_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1585 : CellCertificate := {
  arc := arc003
  norm := norm1585
  time := time1585
  geometry := ⟨(41/200),(563629/1000000),(481763/500000),(870927/1000000)⟩
  tangent := ⟨129720,30169,106546⟩
}
theorem cell1585_valid : cell1585.Valid where
  arc := arc003_valid
  norm := norm1585_valid
  time := time1585_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1586 : CellCertificate := {
  arc := arc004
  norm := norm1586
  time := time1586
  geometry := ⟨(123/400),(563629/1000000),(481763/500000),(870927/1000000)⟩
  tangent := ⟨129720,30169,106546⟩
}
theorem cell1586_valid : cell1586.Valid where
  arc := arc004_valid
  norm := norm1586_valid
  time := time1586_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1587 : CellCertificate := {
  arc := arc005
  norm := norm1587
  time := time1587
  geometry := ⟨(287/800),(563629/1000000),(481763/500000),(870927/1000000)⟩
  tangent := ⟨129720,30169,106546⟩
}
theorem cell1587_valid : cell1587.Valid where
  arc := arc005_valid
  norm := norm1587_valid
  time := time1587_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1588 : CellCertificate := {
  arc := arc006
  norm := norm1588
  time := time1588
  geometry := ⟨(41/100),(563629/1000000),(481763/500000),(870927/1000000)⟩
  tangent := ⟨129720,30169,106546⟩
}
theorem cell1588_valid : cell1588.Valid where
  arc := arc006_valid
  norm := norm1588_valid
  time := time1588_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1589 : CellCertificate := {
  arc := arc009
  norm := norm1589
  time := time1589
  geometry := ⟨(87/200),(636099/1000000),(480953/500000),(876017/1000000)⟩
  tangent := ⟨135626,33087,103468⟩
}
theorem cell1589_valid : cell1589.Valid where
  arc := arc009_valid
  norm := norm1589_valid
  time := time1589_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
