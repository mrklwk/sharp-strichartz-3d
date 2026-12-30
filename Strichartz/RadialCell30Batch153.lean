module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch153
import all Strichartz.RadialEndpoint30NormBatch153
public import Strichartz.RadialAssembly30TimeBatch153
import all Strichartz.RadialAssembly30TimeBatch153

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1530 : CellCertificate := {
  arc := arc012
  norm := norm1530
  time := time1530
  geometry := ⟨(179/400),(63179/100000),(961469/1000000),(175007/200000)⟩
  tangent := ⟨131671,31124,105507⟩
}
theorem cell1530_valid : cell1530.Valid where
  arc := arc012_valid
  norm := norm1530_valid
  time := time1530_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1531 : CellCertificate := {
  arc := arc014
  norm := norm1531
  time := time1531
  geometry := ⟨(23/50),(63179/100000),(961469/1000000),(175007/200000)⟩
  tangent := ⟨131671,31124,105507⟩
}
theorem cell1531_valid : cell1531.Valid where
  arc := arc014_valid
  norm := norm1531_valid
  time := time1531_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1532 : CellCertificate := {
  arc := arc017
  norm := norm1532
  time := time1532
  geometry := ⟨(47/100),(720409/1000000),(29943/31250),(438863/500000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1532_valid : cell1532.Valid where
  arc := arc017_valid
  norm := norm1532_valid
  time := time1532_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1533 : CellCertificate := {
  arc := arc019
  norm := norm1533
  time := time1533
  geometry := ⟨(12/25),(720409/1000000),(29943/31250),(438863/500000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1533_valid : cell1533.Valid where
  arc := arc019_valid
  norm := norm1533_valid
  time := time1533_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1534 : CellCertificate := {
  arc := arc021
  norm := norm1534
  time := time1534
  geometry := ⟨(49/100),(720409/1000000),(29943/31250),(438863/500000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1534_valid : cell1534.Valid where
  arc := arc021_valid
  norm := norm1534_valid
  time := time1534_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1535 : CellCertificate := {
  arc := arc023
  norm := norm1535
  time := time1535
  geometry := ⟨(99/200),(720409/1000000),(29943/31250),(438863/500000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1535_valid : cell1535.Valid where
  arc := arc023_valid
  norm := norm1535_valid
  time := time1535_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1536 : CellCertificate := {
  arc := arc025
  norm := norm1536
  time := time1536
  geometry := ⟨(1/2),(720409/1000000),(29943/31250),(438863/500000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1536_valid : cell1536.Valid where
  arc := arc025_valid
  norm := norm1536_valid
  time := time1536_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1537 : CellCertificate := {
  arc := arc027
  norm := norm1537
  time := time1537
  geometry := ⟨(81/160),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1537_valid : cell1537.Valid where
  arc := arc027_valid
  norm := norm1537_valid
  time := time1537_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1538 : CellCertificate := {
  arc := arc031
  norm := norm1538
  time := time1538
  geometry := ⟨(41/80),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1538_valid : cell1538.Valid where
  arc := arc031_valid
  norm := norm1538_valid
  time := time1538_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1539 : CellCertificate := {
  arc := arc035
  norm := norm1539
  time := time1539
  geometry := ⟨(83/160),(190071/250000),(95453/100000),(54809/62500)⟩
  tangent := ⟨139710,35148,101454⟩
}
theorem cell1539_valid : cell1539.Valid where
  arc := arc035_valid
  norm := norm1539_valid
  time := time1539_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
