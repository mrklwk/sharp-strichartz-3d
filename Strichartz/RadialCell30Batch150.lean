module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch150
import all Strichartz.RadialEndpoint30NormBatch150
public import Strichartz.RadialAssembly30TimeBatch150
import all Strichartz.RadialAssembly30TimeBatch150

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1500 : CellCertificate := {
  arc := arc012
  norm := norm1500
  time := time1500
  geometry := ⟨(179/400),(125877/200000),(961583/1000000),(873677/1000000)⟩
  tangent := ⟨131667,31122,105509⟩
}
theorem cell1500_valid : cell1500.Valid where
  arc := arc012_valid
  norm := norm1500_valid
  time := time1500_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1501 : CellCertificate := {
  arc := arc014
  norm := norm1501
  time := time1501
  geometry := ⟨(23/50),(125877/200000),(961583/1000000),(873677/1000000)⟩
  tangent := ⟨131667,31122,105509⟩
}
theorem cell1501_valid : cell1501.Valid where
  arc := arc014_valid
  norm := norm1501_valid
  time := time1501_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1502 : CellCertificate := {
  arc := arc017
  norm := norm1502
  time := time1502
  geometry := ⟨(47/100),(359649/500000),(957983/1000000),(13707/15625)⟩
  tangent := ⟨135646,33097,103458⟩
}
theorem cell1502_valid : cell1502.Valid where
  arc := arc017_valid
  norm := norm1502_valid
  time := time1502_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1503 : CellCertificate := {
  arc := arc019
  norm := norm1503
  time := time1503
  geometry := ⟨(12/25),(359649/500000),(957983/1000000),(13707/15625)⟩
  tangent := ⟨135646,33097,103458⟩
}
theorem cell1503_valid : cell1503.Valid where
  arc := arc019_valid
  norm := norm1503_valid
  time := time1503_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1504 : CellCertificate := {
  arc := arc021
  norm := norm1504
  time := time1504
  geometry := ⟨(49/100),(359649/500000),(957983/1000000),(13707/15625)⟩
  tangent := ⟨135646,33097,103458⟩
}
theorem cell1504_valid : cell1504.Valid where
  arc := arc021_valid
  norm := norm1504_valid
  time := time1504_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1505 : CellCertificate := {
  arc := arc023
  norm := norm1505
  time := time1505
  geometry := ⟨(99/200),(359649/500000),(957983/1000000),(13707/15625)⟩
  tangent := ⟨135646,33097,103458⟩
}
theorem cell1505_valid : cell1505.Valid where
  arc := arc023_valid
  norm := norm1505_valid
  time := time1505_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1506 : CellCertificate := {
  arc := arc025
  norm := norm1506
  time := time1506
  geometry := ⟨(1/2),(359649/500000),(957983/1000000),(13707/15625)⟩
  tangent := ⟨135646,33097,103458⟩
}
theorem cell1506_valid : cell1506.Valid where
  arc := arc025_valid
  norm := norm1506_valid
  time := time1506_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1507 : CellCertificate := {
  arc := arc027
  norm := norm1507
  time := time1507
  geometry := ⟨(81/160),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1507_valid : cell1507.Valid where
  arc := arc027_valid
  norm := norm1507_valid
  time := time1507_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1508 : CellCertificate := {
  arc := arc031
  norm := norm1508
  time := time1508
  geometry := ⟨(41/80),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1508_valid : cell1508.Valid where
  arc := arc031_valid
  norm := norm1508_valid
  time := time1508_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1509 : CellCertificate := {
  arc := arc035
  norm := norm1509
  time := time1509
  geometry := ⟨(83/160),(189767/250000),(954569/1000000),(437919/500000)⟩
  tangent := ⟨137666,34112,102451⟩
}
theorem cell1509_valid : cell1509.Valid where
  arc := arc035_valid
  norm := norm1509_valid
  time := time1509_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
