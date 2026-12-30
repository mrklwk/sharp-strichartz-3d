module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch156
import all Strichartz.RadialEndpoint30NormBatch156
public import Strichartz.RadialAssembly30TimeBatch156
import all Strichartz.RadialAssembly30TimeBatch156

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1560 : CellCertificate := {
  arc := arc012
  norm := norm1560
  time := time1560
  geometry := ⟨(179/400),(63453/100000),(192339/200000),(437767/500000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1560_valid : cell1560.Valid where
  arc := arc012_valid
  norm := norm1560_valid
  time := time1560_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1561 : CellCertificate := {
  arc := arc014
  norm := norm1561
  time := time1561
  geometry := ⟨(23/50),(63453/100000),(192339/200000),(437767/500000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1561_valid : cell1561.Valid where
  arc := arc014_valid
  norm := norm1561_valid
  time := time1561_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1562 : CellCertificate := {
  arc := arc017
  norm := norm1562
  time := time1562
  geometry := ⟨(47/100),(721611/1000000),(958253/1000000),(87859/100000)⟩
  tangent := ⟨138897,34737,101845⟩
}
theorem cell1562_valid : cell1562.Valid where
  arc := arc017_valid
  norm := norm1562_valid
  time := time1562_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1563 : CellCertificate := {
  arc := arc019
  norm := norm1563
  time := time1563
  geometry := ⟨(12/25),(721611/1000000),(958253/1000000),(87859/100000)⟩
  tangent := ⟨138897,34737,101845⟩
}
theorem cell1563_valid : cell1563.Valid where
  arc := arc019_valid
  norm := norm1563_valid
  time := time1563_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1564 : CellCertificate := {
  arc := arc021
  norm := norm1564
  time := time1564
  geometry := ⟨(49/100),(721611/1000000),(958253/1000000),(87859/100000)⟩
  tangent := ⟨138897,34737,101845⟩
}
theorem cell1564_valid : cell1564.Valid where
  arc := arc021_valid
  norm := norm1564_valid
  time := time1564_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1565 : CellCertificate := {
  arc := arc023
  norm := norm1565
  time := time1565
  geometry := ⟨(99/200),(721611/1000000),(958253/1000000),(87859/100000)⟩
  tangent := ⟨138897,34737,101845⟩
}
theorem cell1565_valid : cell1565.Valid where
  arc := arc023_valid
  norm := norm1565_valid
  time := time1565_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1566 : CellCertificate := {
  arc := arc025
  norm := norm1566
  time := time1566
  geometry := ⟨(1/2),(721611/1000000),(958253/1000000),(87859/100000)⟩
  tangent := ⟨138897,34737,101845⟩
}
theorem cell1566_valid : cell1566.Valid where
  arc := arc025_valid
  norm := norm1566_valid
  time := time1566_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1567 : CellCertificate := {
  arc := arc027
  norm := norm1567
  time := time1567
  geometry := ⟨(81/160),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1567_valid : cell1567.Valid where
  arc := arc027_valid
  norm := norm1567_valid
  time := time1567_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1568 : CellCertificate := {
  arc := arc031
  norm := norm1568
  time := time1568
  geometry := ⟨(41/80),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1568_valid : cell1568.Valid where
  arc := arc031_valid
  norm := norm1568_valid
  time := time1568_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1569 : CellCertificate := {
  arc := arc035
  norm := norm1569
  time := time1569
  geometry := ⟨(83/160),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1569_valid : cell1569.Valid where
  arc := arc035_valid
  norm := norm1569_valid
  time := time1569_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
