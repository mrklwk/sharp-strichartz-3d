module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch144
import all Strichartz.RadialEndpoint30NormBatch144
public import Strichartz.RadialAssembly30TimeBatch144
import all Strichartz.RadialAssembly30TimeBatch144

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1440 : CellCertificate := {
  arc := arc017
  norm := norm1440
  time := time1440
  geometry := ⟨(47/100),(358317/500000),(957849/1000000),(437681/500000)⟩
  tangent := ⟨133653,32104,104473⟩
}
theorem cell1440_valid : cell1440.Valid where
  arc := arc017_valid
  norm := norm1440_valid
  time := time1440_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1441 : CellCertificate := {
  arc := arc019
  norm := norm1441
  time := time1441
  geometry := ⟨(12/25),(358317/500000),(957849/1000000),(437681/500000)⟩
  tangent := ⟨133653,32104,104473⟩
}
theorem cell1441_valid : cell1441.Valid where
  arc := arc019_valid
  norm := norm1441_valid
  time := time1441_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1442 : CellCertificate := {
  arc := arc021
  norm := norm1442
  time := time1442
  geometry := ⟨(49/100),(358317/500000),(957849/1000000),(437681/500000)⟩
  tangent := ⟨133653,32104,104473⟩
}
theorem cell1442_valid : cell1442.Valid where
  arc := arc021_valid
  norm := norm1442_valid
  time := time1442_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1443 : CellCertificate := {
  arc := arc023
  norm := norm1443
  time := time1443
  geometry := ⟨(99/200),(358317/500000),(957849/1000000),(437681/500000)⟩
  tangent := ⟨133653,32104,104473⟩
}
theorem cell1443_valid : cell1443.Valid where
  arc := arc023_valid
  norm := norm1443_valid
  time := time1443_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1444 : CellCertificate := {
  arc := arc025
  norm := norm1444
  time := time1444
  geometry := ⟨(1/2),(358317/500000),(957849/1000000),(437681/500000)⟩
  tangent := ⟨133653,32104,104473⟩
}
theorem cell1444_valid : cell1444.Valid where
  arc := arc025_valid
  norm := norm1444_valid
  time := time1444_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1445 : CellCertificate := {
  arc := arc027
  norm := norm1445
  time := time1445
  geometry := ⟨(81/160),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1445_valid : cell1445.Valid where
  arc := arc027_valid
  norm := norm1445_valid
  time := time1445_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1446 : CellCertificate := {
  arc := arc031
  norm := norm1446
  time := time1446
  geometry := ⟨(41/80),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1446_valid : cell1446.Valid where
  arc := arc031_valid
  norm := norm1446_valid
  time := time1446_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1447 : CellCertificate := {
  arc := arc035
  norm := norm1447
  time := time1447
  geometry := ⟨(83/160),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1447_valid : cell1447.Valid where
  arc := arc035_valid
  norm := norm1447_valid
  time := time1447_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1448 : CellCertificate := {
  arc := arc037
  norm := norm1448
  time := time1448
  geometry := ⟨(21/40),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1448_valid : cell1448.Valid where
  arc := arc037_valid
  norm := norm1448_valid
  time := time1448_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1449 : CellCertificate := {
  arc := arc039
  norm := norm1449
  time := time1449
  geometry := ⟨(17/32),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1449_valid : cell1449.Valid where
  arc := arc039_valid
  norm := norm1449_valid
  time := time1449_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
