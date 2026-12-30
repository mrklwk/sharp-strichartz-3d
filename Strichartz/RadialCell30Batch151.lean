module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch151
import all Strichartz.RadialEndpoint30NormBatch151
public import Strichartz.RadialAssembly30TimeBatch151
import all Strichartz.RadialAssembly30TimeBatch151

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1510 : CellCertificate := {
  arc := arc037
  norm := norm1510
  time := time1510
  geometry := ⟨(21/40),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1510_valid : cell1510.Valid where
  arc := arc037_valid
  norm := norm1510_valid
  time := time1510_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1511 : CellCertificate := {
  arc := arc039
  norm := norm1511
  time := time1511
  geometry := ⟨(17/32),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1511_valid : cell1511.Valid where
  arc := arc039_valid
  norm := norm1511_valid
  time := time1511_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1512 : CellCertificate := {
  arc := arc043
  norm := norm1512
  time := time1512
  geometry := ⟨(43/80),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1512_valid : cell1512.Valid where
  arc := arc043_valid
  norm := norm1512_valid
  time := time1512_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1513 : CellCertificate := {
  arc := arc047
  norm := norm1513
  time := time1513
  geometry := ⟨(87/160),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1513_valid : cell1513.Valid where
  arc := arc047_valid
  norm := norm1513_valid
  time := time1513_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1514 : CellCertificate := {
  arc := arc053
  norm := norm1514
  time := time1514
  geometry := ⟨(11/20),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1514_valid : cell1514.Valid where
  arc := arc053_valid
  norm := norm1514_valid
  time := time1514_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1515 : CellCertificate := {
  arc := arc069
  norm := norm1515
  time := time1515
  geometry := ⟨(9/16),(39129/50000),(951501/1000000),(870979/1000000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1515_valid : cell1515.Valid where
  arc := arc069_valid
  norm := norm1515_valid
  time := time1515_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1516 : CellCertificate := {
  arc := arc082
  norm := norm1516
  time := time1516
  geometry := ⟨(23/40),(39129/50000),(951501/1000000),(870979/1000000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1516_valid : cell1516.Valid where
  arc := arc082_valid
  norm := norm1516_valid
  time := time1516_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1517 : CellCertificate := {
  arc := arc087
  norm := norm1517
  time := time1517
  geometry := ⟨(47/80),(39129/50000),(951501/1000000),(870979/1000000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1517_valid : cell1517.Valid where
  arc := arc087_valid
  norm := norm1517_valid
  time := time1517_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1518 : CellCertificate := {
  arc := arc091
  norm := norm1518
  time := time1518
  geometry := ⟨(3/5),(39129/50000),(951501/1000000),(870979/1000000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1518_valid : cell1518.Valid where
  arc := arc091_valid
  norm := norm1518_valid
  time := time1518_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1519 : CellCertificate := {
  arc := arc095
  norm := norm1519
  time := time1519
  geometry := ⟨(31/50),(202393/250000),(946229/1000000),(433577/500000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1519_valid : cell1519.Valid where
  arc := arc095_valid
  norm := norm1519_valid
  time := time1519_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
