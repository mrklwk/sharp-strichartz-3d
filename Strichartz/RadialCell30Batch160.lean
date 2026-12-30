module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch160
import all Strichartz.RadialEndpoint30NormBatch160
public import Strichartz.RadialAssembly30TimeBatch160
import all Strichartz.RadialAssembly30TimeBatch160

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1600 : CellCertificate := {
  arc := arc037
  norm := norm1600
  time := time1600
  geometry := ⟨(21/40),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1600_valid : cell1600.Valid where
  arc := arc037_valid
  norm := norm1600_valid
  time := time1600_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1601 : CellCertificate := {
  arc := arc039
  norm := norm1601
  time := time1601
  geometry := ⟨(17/32),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1601_valid : cell1601.Valid where
  arc := arc039_valid
  norm := norm1601_valid
  time := time1601_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1602 : CellCertificate := {
  arc := arc043
  norm := norm1602
  time := time1602
  geometry := ⟨(43/80),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1602_valid : cell1602.Valid where
  arc := arc043_valid
  norm := norm1602_valid
  time := time1602_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1603 : CellCertificate := {
  arc := arc047
  norm := norm1603
  time := time1603
  geometry := ⟨(87/160),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1603_valid : cell1603.Valid where
  arc := arc047_valid
  norm := norm1603_valid
  time := time1603_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1604 : CellCertificate := {
  arc := arc053
  norm := norm1604
  time := time1604
  geometry := ⟨(11/20),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1604_valid : cell1604.Valid where
  arc := arc053_valid
  norm := norm1604_valid
  time := time1604_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1605 : CellCertificate := {
  arc := arc069
  norm := norm1605
  time := time1605
  geometry := ⟨(9/16),(392921/500000),(237809/250000),(874607/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1605_valid : cell1605.Valid where
  arc := arc069_valid
  norm := norm1605_valid
  time := time1605_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1606 : CellCertificate := {
  arc := arc082
  norm := norm1606
  time := time1606
  geometry := ⟨(23/40),(392921/500000),(237809/250000),(874607/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1606_valid : cell1606.Valid where
  arc := arc082_valid
  norm := norm1606_valid
  time := time1606_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1607 : CellCertificate := {
  arc := arc087
  norm := norm1607
  time := time1607
  geometry := ⟨(47/80),(392921/500000),(237809/250000),(874607/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1607_valid : cell1607.Valid where
  arc := arc087_valid
  norm := norm1607_valid
  time := time1607_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1608 : CellCertificate := {
  arc := arc091
  norm := norm1608
  time := time1608
  geometry := ⟨(3/5),(392921/500000),(237809/250000),(874607/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1608_valid : cell1608.Valid where
  arc := arc091_valid
  norm := norm1608_valid
  time := time1608_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1609 : CellCertificate := {
  arc := arc095
  norm := norm1609
  time := time1609
  geometry := ⟨(31/50),(6499/8000),(23649/25000),(871083/1000000)⟩
  tangent := ⟨141786,36208,100464⟩
}
theorem cell1609_valid : cell1609.Valid where
  arc := arc095_valid
  norm := norm1609_valid
  time := time1609_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
