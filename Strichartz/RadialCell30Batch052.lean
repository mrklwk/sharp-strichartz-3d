module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch052
import all Strichartz.RadialEndpoint30NormBatch052
public import Strichartz.RadialAssembly30TimeBatch052
import all Strichartz.RadialAssembly30TimeBatch052

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0520 : CellCertificate := {
  arc := arc051
  norm := norm0520
  time := time0520
  geometry := ⟨(87/160),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0520_valid : cell0520.Valid where
  arc := arc051_valid
  norm := norm0520_valid
  time := time0520_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0521 : CellCertificate := {
  arc := arc053
  norm := norm0521
  time := time0521
  geometry := ⟨(54531/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0521_valid : cell0521.Valid where
  arc := arc053_valid
  norm := norm0521_valid
  time := time0521_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0522 : CellCertificate := {
  arc := arc055
  norm := norm0522
  time := time0522
  geometry := ⟨(54609/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0522_valid : cell0522.Valid where
  arc := arc055_valid
  norm := norm0522_valid
  time := time0522_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0523 : CellCertificate := {
  arc := arc057
  norm := norm0523
  time := time0523
  geometry := ⟨(54687/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0523_valid : cell0523.Valid where
  arc := arc057_valid
  norm := norm0523_valid
  time := time0523_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0524 : CellCertificate := {
  arc := arc059
  norm := norm0524
  time := time0524
  geometry := ⟨(10953/20000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0524_valid : cell0524.Valid where
  arc := arc059_valid
  norm := norm0524_valid
  time := time0524_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0525 : CellCertificate := {
  arc := arc061
  norm := norm0525
  time := time0525
  geometry := ⟨(54843/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0525_valid : cell0525.Valid where
  arc := arc061_valid
  norm := norm0525_valid
  time := time0525_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0526 : CellCertificate := {
  arc := arc063
  norm := norm0526
  time := time0526
  geometry := ⟨(54921/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0526_valid : cell0526.Valid where
  arc := arc063_valid
  norm := norm0526_valid
  time := time0526_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0527 : CellCertificate := {
  arc := arc065
  norm := norm0527
  time := time0527
  geometry := ⟨(11/20),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0527_valid : cell0527.Valid where
  arc := arc065_valid
  norm := norm0527_valid
  time := time0527_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0528 : CellCertificate := {
  arc := arc069
  norm := norm0528
  time := time0528
  geometry := ⟨(13789/25000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0528_valid : cell0528.Valid where
  arc := arc069_valid
  norm := norm0528_valid
  time := time0528_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0529 : CellCertificate := {
  arc := arc073
  norm := norm0529
  time := time0529
  geometry := ⟨(3457/6250),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0529_valid : cell0529.Valid where
  arc := arc073_valid
  norm := norm0529_valid
  time := time0529_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
