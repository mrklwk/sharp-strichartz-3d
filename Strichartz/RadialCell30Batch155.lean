module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch155
import all Strichartz.RadialEndpoint30NormBatch155
public import Strichartz.RadialAssembly30TimeBatch155
import all Strichartz.RadialAssembly30TimeBatch155

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1550 : CellCertificate := {
  arc := arc100
  norm := norm1550
  time := time1550
  geometry := ⟨(16/25),(162107/200000),(473061/500000),(1737/2000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell1550_valid : cell1550.Valid where
  arc := arc100_valid
  norm := norm1550_valid
  time := time1550_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1551 : CellCertificate := {
  arc := arc102
  norm := norm1551
  time := time1551
  geometry := ⟨(17/25),(162107/200000),(473061/500000),(1737/2000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell1551_valid : cell1551.Valid where
  arc := arc102_valid
  norm := norm1551_valid
  time := time1551_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1552 : CellCertificate := {
  arc := arc105
  norm := norm1552
  time := time1552
  geometry := ⟨(4/5),(851389/1000000),(936397/1000000),(866511/1000000)⟩
  tangent := ⟨139698,35142,101460⟩
}
theorem cell1552_valid : cell1552.Valid where
  arc := arc105_valid
  norm := norm1552_valid
  time := time1552_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1553 : CellCertificate := {
  arc := arc107
  norm := norm1553
  time := time1553
  geometry := ⟨1,(69/100),(927917/1000000),(854837/1000000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1553_valid : cell1553.Valid where
  arc := arc107_valid
  norm := norm1553_valid
  time := time1553_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1554 : CellCertificate := {
  arc := arc000
  norm := norm1554
  time := time1554
  geometry := ⟨(41/400),(35079/62500),(60207/62500),(435119/500000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1554_valid : cell1554.Valid where
  arc := arc000_valid
  norm := norm1554_valid
  time := time1554_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1555 : CellCertificate := {
  arc := arc003
  norm := norm1555
  time := time1555
  geometry := ⟨(41/200),(35079/62500),(60207/62500),(435119/500000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1555_valid : cell1555.Valid where
  arc := arc003_valid
  norm := norm1555_valid
  time := time1555_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1556 : CellCertificate := {
  arc := arc004
  norm := norm1556
  time := time1556
  geometry := ⟨(123/400),(35079/62500),(60207/62500),(435119/500000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1556_valid : cell1556.Valid where
  arc := arc004_valid
  norm := norm1556_valid
  time := time1556_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1557 : CellCertificate := {
  arc := arc005
  norm := norm1557
  time := time1557
  geometry := ⟨(287/800),(35079/62500),(60207/62500),(435119/500000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1557_valid : cell1557.Valid where
  arc := arc005_valid
  norm := norm1557_valid
  time := time1557_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1558 : CellCertificate := {
  arc := arc006
  norm := norm1558
  time := time1558
  geometry := ⟨(41/100),(35079/62500),(60207/62500),(435119/500000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1558_valid : cell1558.Valid where
  arc := arc006_valid
  norm := norm1558_valid
  time := time1558_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1559 : CellCertificate := {
  arc := arc009
  norm := norm1559
  time := time1559
  geometry := ⟨(87/200),(63453/100000),(192339/200000),(437767/500000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1559_valid : cell1559.Valid where
  arc := arc009_valid
  norm := norm1559_valid
  time := time1559_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
