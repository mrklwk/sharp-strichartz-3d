module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch163
import all Strichartz.RadialEndpoint30NormBatch163
public import Strichartz.RadialAssembly30TimeBatch163
import all Strichartz.RadialAssembly30TimeBatch163

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1630 : CellCertificate := {
  arc := arc037
  norm := norm1630
  time := time1630
  geometry := ⟨(21/40),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1630_valid : cell1630.Valid where
  arc := arc037_valid
  norm := norm1630_valid
  time := time1630_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1631 : CellCertificate := {
  arc := arc039
  norm := norm1631
  time := time1631
  geometry := ⟨(17/32),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1631_valid : cell1631.Valid where
  arc := arc039_valid
  norm := norm1631_valid
  time := time1631_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1632 : CellCertificate := {
  arc := arc043
  norm := norm1632
  time := time1632
  geometry := ⟨(43/80),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1632_valid : cell1632.Valid where
  arc := arc043_valid
  norm := norm1632_valid
  time := time1632_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1633 : CellCertificate := {
  arc := arc047
  norm := norm1633
  time := time1633
  geometry := ⟨(87/160),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1633_valid : cell1633.Valid where
  arc := arc047_valid
  norm := norm1633_valid
  time := time1633_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1634 : CellCertificate := {
  arc := arc053
  norm := norm1634
  time := time1634
  geometry := ⟨(11/20),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1634_valid : cell1634.Valid where
  arc := arc053_valid
  norm := norm1634_valid
  time := time1634_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1635 : CellCertificate := {
  arc := arc069
  norm := norm1635
  time := time1635
  geometry := ⟨(9/16),(786987/1000000),(951151/1000000),(438029/500000)⟩
  tangent := ⟨143781,37235,99531⟩
}
theorem cell1635_valid : cell1635.Valid where
  arc := arc069_valid
  norm := norm1635_valid
  time := time1635_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1636 : CellCertificate := {
  arc := arc082
  norm := norm1636
  time := time1636
  geometry := ⟨(23/40),(786987/1000000),(951151/1000000),(438029/500000)⟩
  tangent := ⟨143781,37235,99531⟩
}
theorem cell1636_valid : cell1636.Valid where
  arc := arc082_valid
  norm := norm1636_valid
  time := time1636_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1637 : CellCertificate := {
  arc := arc087
  norm := norm1637
  time := time1637
  geometry := ⟨(47/80),(786987/1000000),(951151/1000000),(438029/500000)⟩
  tangent := ⟨143781,37235,99531⟩
}
theorem cell1637_valid : cell1637.Valid where
  arc := arc087_valid
  norm := norm1637_valid
  time := time1637_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1638 : CellCertificate := {
  arc := arc091
  norm := norm1638
  time := time1638
  geometry := ⟨(3/5),(786987/1000000),(951151/1000000),(438029/500000)⟩
  tangent := ⟨143781,37235,99531⟩
}
theorem cell1638_valid : cell1638.Valid where
  arc := arc091_valid
  norm := norm1638_valid
  time := time1638_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1639 : CellCertificate := {
  arc := arc095
  norm := norm1639
  time := time1639
  geometry := ⟨(31/50),(813579/1000000),(236453/250000),(87241/100000)⟩
  tangent := ⟨144051,37375,99405⟩
}
theorem cell1639_valid : cell1639.Valid where
  arc := arc095_valid
  norm := norm1639_valid
  time := time1639_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
