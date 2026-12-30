module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch050
import all Strichartz.RadialEndpoint30NormBatch050
public import Strichartz.RadialAssembly30TimeBatch050
import all Strichartz.RadialAssembly30TimeBatch050

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0500 : CellCertificate := {
  arc := arc023
  norm := norm0500
  time := time0500
  geometry := ⟨(99/200),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0500_valid : cell0500.Valid where
  arc := arc023_valid
  norm := norm0500_valid
  time := time0500_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0501 : CellCertificate := {
  arc := arc025
  norm := norm0501
  time := time0501
  geometry := ⟨(199/400),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0501_valid : cell0501.Valid where
  arc := arc025_valid
  norm := norm0501_valid
  time := time0501_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0502 : CellCertificate := {
  arc := arc026
  norm := norm0502
  time := time0502
  geometry := ⟨(1/2),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0502_valid : cell0502.Valid where
  arc := arc026_valid
  norm := norm0502_valid
  time := time0502_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0503 : CellCertificate := {
  arc := arc027
  norm := norm0503
  time := time0503
  geometry := ⟨(12539/25000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0503_valid : cell0503.Valid where
  arc := arc027_valid
  norm := norm0503_valid
  time := time0503_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0504 : CellCertificate := {
  arc := arc028
  norm := norm0504
  time := time0504
  geometry := ⟨(6289/12500),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0504_valid : cell0504.Valid where
  arc := arc028_valid
  norm := norm0504_valid
  time := time0504_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0505 : CellCertificate := {
  arc := arc029
  norm := norm0505
  time := time0505
  geometry := ⟨(81/160),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0505_valid : cell0505.Valid where
  arc := arc029_valid
  norm := norm0505_valid
  time := time0505_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0506 : CellCertificate := {
  arc := arc031
  norm := norm0506
  time := time0506
  geometry := ⟨(50937/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0506_valid : cell0506.Valid where
  arc := arc031_valid
  norm := norm0506_valid
  time := time0506_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0507 : CellCertificate := {
  arc := arc033
  norm := norm0507
  time := time0507
  geometry := ⟨(41/80),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0507_valid : cell0507.Valid where
  arc := arc033_valid
  norm := norm0507_valid
  time := time0507_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0508 : CellCertificate := {
  arc := arc035
  norm := norm0508
  time := time0508
  geometry := ⟨(25781/50000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0508_valid : cell0508.Valid where
  arc := arc035_valid
  norm := norm0508_valid
  time := time0508_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0509 : CellCertificate := {
  arc := arc036
  norm := norm0509
  time := time0509
  geometry := ⟨(83/160),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0509_valid : cell0509.Valid where
  arc := arc036_valid
  norm := norm0509_valid
  time := time0509_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
