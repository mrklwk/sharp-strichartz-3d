module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch154
import all Strichartz.RadialEndpoint30NormBatch154
public import Strichartz.RadialAssembly30TimeBatch154
import all Strichartz.RadialAssembly30TimeBatch154

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1540 : CellCertificate := {
  arc := arc037
  norm := norm1540
  time := time1540
  geometry := ⟨(21/40),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1540_valid : cell1540.Valid where
  arc := arc037_valid
  norm := norm1540_valid
  time := time1540_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1541 : CellCertificate := {
  arc := arc039
  norm := norm1541
  time := time1541
  geometry := ⟨(17/32),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1541_valid : cell1541.Valid where
  arc := arc039_valid
  norm := norm1541_valid
  time := time1541_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1542 : CellCertificate := {
  arc := arc043
  norm := norm1542
  time := time1542
  geometry := ⟨(43/80),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1542_valid : cell1542.Valid where
  arc := arc043_valid
  norm := norm1542_valid
  time := time1542_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1543 : CellCertificate := {
  arc := arc047
  norm := norm1543
  time := time1543
  geometry := ⟨(87/160),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1543_valid : cell1543.Valid where
  arc := arc047_valid
  norm := norm1543_valid
  time := time1543_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1544 : CellCertificate := {
  arc := arc053
  norm := norm1544
  time := time1544
  geometry := ⟨(11/20),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1544_valid : cell1544.Valid where
  arc := arc053_valid
  norm := norm1544_valid
  time := time1544_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1545 : CellCertificate := {
  arc := arc069
  norm := norm1545
  time := time1545
  geometry := ⟨(9/16),(783779/1000000),(19029/20000),(872193/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell1545_valid : cell1545.Valid where
  arc := arc069_valid
  norm := norm1545_valid
  time := time1545_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1546 : CellCertificate := {
  arc := arc082
  norm := norm1546
  time := time1546
  geometry := ⟨(23/40),(783779/1000000),(19029/20000),(872193/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell1546_valid : cell1546.Valid where
  arc := arc082_valid
  norm := norm1546_valid
  time := time1546_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1547 : CellCertificate := {
  arc := arc087
  norm := norm1547
  time := time1547
  geometry := ⟨(47/80),(783779/1000000),(19029/20000),(872193/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell1547_valid : cell1547.Valid where
  arc := arc087_valid
  norm := norm1547_valid
  time := time1547_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1548 : CellCertificate := {
  arc := arc091
  norm := norm1548
  time := time1548
  geometry := ⟨(3/5),(783779/1000000),(19029/20000),(872193/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell1548_valid : cell1548.Valid where
  arc := arc091_valid
  norm := norm1548_valid
  time := time1548_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1549 : CellCertificate := {
  arc := arc095
  norm := norm1549
  time := time1549
  geometry := ⟨(31/50),(162107/200000),(473061/500000),(1737/2000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell1549_valid : cell1549.Valid where
  arc := arc095_valid
  norm := norm1549_valid
  time := time1549_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
