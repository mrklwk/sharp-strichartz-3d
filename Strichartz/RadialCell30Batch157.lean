module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch157
import all Strichartz.RadialEndpoint30NormBatch157
public import Strichartz.RadialAssembly30TimeBatch157
import all Strichartz.RadialAssembly30TimeBatch157

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1570 : CellCertificate := {
  arc := arc037
  norm := norm1570
  time := time1570
  geometry := ⟨(21/40),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1570_valid : cell1570.Valid where
  arc := arc037_valid
  norm := norm1570_valid
  time := time1570_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1571 : CellCertificate := {
  arc := arc039
  norm := norm1571
  time := time1571
  geometry := ⟨(17/32),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1571_valid : cell1571.Valid where
  arc := arc039_valid
  norm := norm1571_valid
  time := time1571_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1572 : CellCertificate := {
  arc := arc043
  norm := norm1572
  time := time1572
  geometry := ⟨(43/80),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1572_valid : cell1572.Valid where
  arc := arc043_valid
  norm := norm1572_valid
  time := time1572_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1573 : CellCertificate := {
  arc := arc047
  norm := norm1573
  time := time1573
  geometry := ⟨(87/160),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1573_valid : cell1573.Valid where
  arc := arc047_valid
  norm := norm1573_valid
  time := time1573_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1574 : CellCertificate := {
  arc := arc053
  norm := norm1574
  time := time1574
  geometry := ⟨(11/20),(761451/1000000),(1193/1250),(878299/1000000)⟩
  tangent := ⟨141782,36206,100466⟩
}
theorem cell1574_valid : cell1574.Valid where
  arc := arc053_valid
  norm := norm1574_valid
  time := time1574_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1575 : CellCertificate := {
  arc := arc069
  norm := norm1575
  time := time1575
  geometry := ⟨(9/16),(392397/500000),(475657/500000),(873557/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1575_valid : cell1575.Valid where
  arc := arc069_valid
  norm := norm1575_valid
  time := time1575_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1576 : CellCertificate := {
  arc := arc082
  norm := norm1576
  time := time1576
  geometry := ⟨(23/40),(392397/500000),(475657/500000),(873557/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1576_valid : cell1576.Valid where
  arc := arc082_valid
  norm := norm1576_valid
  time := time1576_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1577 : CellCertificate := {
  arc := arc087
  norm := norm1577
  time := time1577
  geometry := ⟨(47/80),(392397/500000),(475657/500000),(873557/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1577_valid : cell1577.Valid where
  arc := arc087_valid
  norm := norm1577_valid
  time := time1577_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1578 : CellCertificate := {
  arc := arc091
  norm := norm1578
  time := time1578
  geometry := ⟨(3/5),(392397/500000),(475657/500000),(873557/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1578_valid : cell1578.Valid where
  arc := arc091_valid
  norm := norm1578_valid
  time := time1578_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1579 : CellCertificate := {
  arc := arc095
  norm := norm1579
  time := time1579
  geometry := ⟨(31/50),(101447/125000),(946007/1000000),(108723/125000)⟩
  tangent := ⟨141777,36203,100469⟩
}
theorem cell1579_valid : cell1579.Valid where
  arc := arc095_valid
  norm := norm1579_valid
  time := time1579_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
