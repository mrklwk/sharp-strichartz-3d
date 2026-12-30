module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch148
import all Strichartz.RadialEndpoint30NormBatch148
public import Strichartz.RadialAssembly30TimeBatch148
import all Strichartz.RadialAssembly30TimeBatch148

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1480 : CellCertificate := {
  arc := arc039
  norm := norm1480
  time := time1480
  geometry := ⟨(17/32),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1480_valid : cell1480.Valid where
  arc := arc039_valid
  norm := norm1480_valid
  time := time1480_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1481 : CellCertificate := {
  arc := arc043
  norm := norm1481
  time := time1481
  geometry := ⟨(43/80),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1481_valid : cell1481.Valid where
  arc := arc043_valid
  norm := norm1481_valid
  time := time1481_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1482 : CellCertificate := {
  arc := arc047
  norm := norm1482
  time := time1482
  geometry := ⟨(87/160),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1482_valid : cell1482.Valid where
  arc := arc047_valid
  norm := norm1482_valid
  time := time1482_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1483 : CellCertificate := {
  arc := arc053
  norm := norm1483
  time := time1483
  geometry := ⟨(11/20),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1483_valid : cell1483.Valid where
  arc := arc053_valid
  norm := norm1483_valid
  time := time1483_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1484 : CellCertificate := {
  arc := arc069
  norm := norm1484
  time := time1484
  geometry := ⟨(89/160),(48841/62500),(237891/250000),(869741/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1484_valid : cell1484.Valid where
  arc := arc069_valid
  norm := norm1484_valid
  time := time1484_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1485 : CellCertificate := {
  arc := arc078
  norm := norm1485
  time := time1485
  geometry := ⟨(9/16),(48841/62500),(237891/250000),(869741/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1485_valid : cell1485.Valid where
  arc := arc078_valid
  norm := norm1485_valid
  time := time1485_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1486 : CellCertificate := {
  arc := arc082
  norm := norm1486
  time := time1486
  geometry := ⟨(23/40),(48841/62500),(237891/250000),(869741/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1486_valid : cell1486.Valid where
  arc := arc082_valid
  norm := norm1486_valid
  time := time1486_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1487 : CellCertificate := {
  arc := arc087
  norm := norm1487
  time := time1487
  geometry := ⟨(47/80),(48841/62500),(237891/250000),(869741/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1487_valid : cell1487.Valid where
  arc := arc087_valid
  norm := norm1487_valid
  time := time1487_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1488 : CellCertificate := {
  arc := arc091
  norm := norm1488
  time := time1488
  geometry := ⟨(3/5),(48841/62500),(237891/250000),(869741/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1488_valid : cell1488.Valid where
  arc := arc091_valid
  norm := norm1488_valid
  time := time1488_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1489 : CellCertificate := {
  arc := arc095
  norm := norm1489
  time := time1489
  geometry := ⟨(31/50),(404281/500000),(189261/200000),(173193/200000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1489_valid : cell1489.Valid where
  arc := arc095_valid
  norm := norm1489_valid
  time := time1489_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
