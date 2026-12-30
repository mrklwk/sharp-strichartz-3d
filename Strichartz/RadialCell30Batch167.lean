module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch167
import all Strichartz.RadialEndpoint30NormBatch167
public import Strichartz.RadialAssembly30TimeBatch167
import all Strichartz.RadialAssembly30TimeBatch167

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1670 : CellCertificate := {
  arc := arc100
  norm := norm1670
  time := time1670
  geometry := ⟨(16/25),(814581/1000000),(945701/1000000),(699/800)⟩
  tangent := ⟨145437,38092,98772⟩
}
theorem cell1670_valid : cell1670.Valid where
  arc := arc100_valid
  norm := norm1670_valid
  time := time1670_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1671 : CellCertificate := {
  arc := arc102
  norm := norm1671
  time := time1671
  geometry := ⟨(17/25),(814581/1000000),(945701/1000000),(699/800)⟩
  tangent := ⟨145437,38092,98772⟩
}
theorem cell1671_valid : cell1671.Valid where
  arc := arc102_valid
  norm := norm1671_valid
  time := time1671_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1672 : CellCertificate := {
  arc := arc105
  norm := norm1672
  time := time1672
  geometry := ⟨(4/5),(853283/1000000),(234203/250000),(869819/1000000)⟩
  tangent := ⟨144354,37531,99267⟩
}
theorem cell1672_valid : cell1672.Valid where
  arc := arc105_valid
  norm := norm1672_valid
  time := time1672_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1673 : CellCertificate := {
  arc := arc107
  norm := norm1673
  time := time1673
  geometry := ⟨1,(69/100),(928637/1000000),(857481/1000000)⟩
  tangent := ⟨139647,35116,101484⟩
}
theorem cell1673_valid : cell1673.Valid where
  arc := arc107_valid
  norm := norm1673_valid
  time := time1673_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1674 : CellCertificate := {
  arc := arc000
  norm := norm1674
  time := time1674
  geometry := ⟨(41/400),(570211/1000000),(481909/500000),(174779/200000)⟩
  tangent := ⟨133642,32098,104480⟩
}
theorem cell1674_valid : cell1674.Valid where
  arc := arc000_valid
  norm := norm1674_valid
  time := time1674_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1675 : CellCertificate := {
  arc := arc003
  norm := norm1675
  time := time1675
  geometry := ⟨(41/200),(570211/1000000),(481909/500000),(174779/200000)⟩
  tangent := ⟨133642,32098,104480⟩
}
theorem cell1675_valid : cell1675.Valid where
  arc := arc003_valid
  norm := norm1675_valid
  time := time1675_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1676 : CellCertificate := {
  arc := arc004
  norm := norm1676
  time := time1676
  geometry := ⟨(123/400),(570211/1000000),(481909/500000),(174779/200000)⟩
  tangent := ⟨133642,32098,104480⟩
}
theorem cell1676_valid : cell1676.Valid where
  arc := arc004_valid
  norm := norm1676_valid
  time := time1676_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1677 : CellCertificate := {
  arc := arc005
  norm := norm1677
  time := time1677
  geometry := ⟨(287/800),(570211/1000000),(481909/500000),(174779/200000)⟩
  tangent := ⟨133642,32098,104480⟩
}
theorem cell1677_valid : cell1677.Valid where
  arc := arc005_valid
  norm := norm1677_valid
  time := time1677_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1678 : CellCertificate := {
  arc := arc006
  norm := norm1678
  time := time1678
  geometry := ⟨(41/100),(570211/1000000),(481909/500000),(174779/200000)⟩
  tangent := ⟨133642,32098,104480⟩
}
theorem cell1678_valid : cell1678.Valid where
  arc := arc006_valid
  norm := norm1678_valid
  time := time1678_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1679 : CellCertificate := {
  arc := arc009
  norm := norm1679
  time := time1679
  geometry := ⟨(87/200),(642513/1000000),(120269/125000),(175767/200000)⟩
  tangent := ⟨139217,34899,101690⟩
}
theorem cell1679_valid : cell1679.Valid where
  arc := arc009_valid
  norm := norm1679_valid
  time := time1679_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
