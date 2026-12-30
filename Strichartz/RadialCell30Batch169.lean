module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch169
import all Strichartz.RadialEndpoint30NormBatch169
public import Strichartz.RadialAssembly30TimeBatch169
import all Strichartz.RadialAssembly30TimeBatch169

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1690 : CellCertificate := {
  arc := arc037
  norm := norm1690
  time := time1690
  geometry := ⟨(21/40),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1690_valid : cell1690.Valid where
  arc := arc037_valid
  norm := norm1690_valid
  time := time1690_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1691 : CellCertificate := {
  arc := arc039
  norm := norm1691
  time := time1691
  geometry := ⟨(17/32),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1691_valid : cell1691.Valid where
  arc := arc039_valid
  norm := norm1691_valid
  time := time1691_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1692 : CellCertificate := {
  arc := arc043
  norm := norm1692
  time := time1692
  geometry := ⟨(43/80),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1692_valid : cell1692.Valid where
  arc := arc043_valid
  norm := norm1692_valid
  time := time1692_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1693 : CellCertificate := {
  arc := arc047
  norm := norm1693
  time := time1693
  geometry := ⟨(87/160),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1693_valid : cell1693.Valid where
  arc := arc047_valid
  norm := norm1693_valid
  time := time1693_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1694 : CellCertificate := {
  arc := arc053
  norm := norm1694
  time := time1694
  geometry := ⟨(11/20),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1694_valid : cell1694.Valid where
  arc := arc053_valid
  norm := norm1694_valid
  time := time1694_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1695 : CellCertificate := {
  arc := arc069
  norm := norm1695
  time := time1695
  geometry := ⟨(9/16),(394667/500000),(950951/1000000),(439287/500000)⟩
  tangent := ⟨146586,38689,98254⟩
}
theorem cell1695_valid : cell1695.Valid where
  arc := arc069_valid
  norm := norm1695_valid
  time := time1695_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1696 : CellCertificate := {
  arc := arc082
  norm := norm1696
  time := time1696
  geometry := ⟨(23/40),(394667/500000),(950951/1000000),(439287/500000)⟩
  tangent := ⟨146586,38689,98254⟩
}
theorem cell1696_valid : cell1696.Valid where
  arc := arc082_valid
  norm := norm1696_valid
  time := time1696_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1697 : CellCertificate := {
  arc := arc087
  norm := norm1697
  time := time1697
  geometry := ⟨(47/80),(394667/500000),(950951/1000000),(439287/500000)⟩
  tangent := ⟨146586,38689,98254⟩
}
theorem cell1697_valid : cell1697.Valid where
  arc := arc087_valid
  norm := norm1697_valid
  time := time1697_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1698 : CellCertificate := {
  arc := arc091
  norm := norm1698
  time := time1698
  geometry := ⟨(3/5),(394667/500000),(950951/1000000),(439287/500000)⟩
  tangent := ⟨146586,38689,98254⟩
}
theorem cell1698_valid : cell1698.Valid where
  arc := arc091_valid
  norm := norm1698_valid
  time := time1698_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1699 : CellCertificate := {
  arc := arc095
  norm := norm1699
  time := time1699
  geometry := ⟨(31/50),(407799/500000),(945611/1000000),(875043/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell1699_valid : cell1699.Valid where
  arc := arc095_valid
  norm := norm1699_valid
  time := time1699_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
