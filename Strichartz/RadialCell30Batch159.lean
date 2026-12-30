module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch159
import all Strichartz.RadialEndpoint30NormBatch159
public import Strichartz.RadialAssembly30TimeBatch159
import all Strichartz.RadialAssembly30TimeBatch159

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1590 : CellCertificate := {
  arc := arc012
  norm := norm1590
  time := time1590
  geometry := ⟨(179/400),(636099/1000000),(480953/500000),(876017/1000000)⟩
  tangent := ⟨135626,33087,103468⟩
}
theorem cell1590_valid : cell1590.Valid where
  arc := arc012_valid
  norm := norm1590_valid
  time := time1590_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1591 : CellCertificate := {
  arc := arc014
  norm := norm1591
  time := time1591
  geometry := ⟨(23/50),(636099/1000000),(480953/500000),(876017/1000000)⟩
  tangent := ⟨135626,33087,103468⟩
}
theorem cell1591_valid : cell1591.Valid where
  arc := arc014_valid
  norm := norm1591_valid
  time := time1591_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1592 : CellCertificate := {
  arc := arc017
  norm := norm1592
  time := time1592
  geometry := ⟨(47/100),(180483/250000),(239603/250000),(439929/500000)⟩
  tangent := ⟨139758,35173,101430⟩
}
theorem cell1592_valid : cell1592.Valid where
  arc := arc017_valid
  norm := norm1592_valid
  time := time1592_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1593 : CellCertificate := {
  arc := arc019
  norm := norm1593
  time := time1593
  geometry := ⟨(12/25),(180483/250000),(239603/250000),(439929/500000)⟩
  tangent := ⟨139758,35173,101430⟩
}
theorem cell1593_valid : cell1593.Valid where
  arc := arc019_valid
  norm := norm1593_valid
  time := time1593_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1594 : CellCertificate := {
  arc := arc021
  norm := norm1594
  time := time1594
  geometry := ⟨(49/100),(180483/250000),(239603/250000),(439929/500000)⟩
  tangent := ⟨139758,35173,101430⟩
}
theorem cell1594_valid : cell1594.Valid where
  arc := arc021_valid
  norm := norm1594_valid
  time := time1594_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1595 : CellCertificate := {
  arc := arc023
  norm := norm1595
  time := time1595
  geometry := ⟨(99/200),(180483/250000),(239603/250000),(439929/500000)⟩
  tangent := ⟨139758,35173,101430⟩
}
theorem cell1595_valid : cell1595.Valid where
  arc := arc023_valid
  norm := norm1595_valid
  time := time1595_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1596 : CellCertificate := {
  arc := arc025
  norm := norm1596
  time := time1596
  geometry := ⟨(1/2),(180483/250000),(239603/250000),(439929/500000)⟩
  tangent := ⟨139758,35173,101430⟩
}
theorem cell1596_valid : cell1596.Valid where
  arc := arc025_valid
  norm := norm1596_valid
  time := time1596_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1597 : CellCertificate := {
  arc := arc027
  norm := norm1597
  time := time1597
  geometry := ⟨(81/160),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1597_valid : cell1597.Valid where
  arc := arc027_valid
  norm := norm1597_valid
  time := time1597_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1598 : CellCertificate := {
  arc := arc031
  norm := norm1598
  time := time1598
  geometry := ⟨(41/80),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1598_valid : cell1598.Valid where
  arc := arc031_valid
  norm := norm1598_valid
  time := time1598_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1599 : CellCertificate := {
  arc := arc035
  norm := norm1599
  time := time1599
  geometry := ⟨(83/160),(763139/1000000),(95411/100000),(880013/1000000)⟩
  tangent := ⟨141785,36207,100465⟩
}
theorem cell1599_valid : cell1599.Valid where
  arc := arc035_valid
  norm := norm1599_valid
  time := time1599_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
