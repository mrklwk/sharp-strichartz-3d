module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch053
import all Strichartz.RadialEndpoint30NormBatch053
public import Strichartz.RadialAssembly30TimeBatch053
import all Strichartz.RadialAssembly30TimeBatch053

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0530 : CellCertificate := {
  arc := arc075
  norm := norm0530
  time := time0530
  geometry := ⟨(13867/25000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0530_valid : cell0530.Valid where
  arc := arc075_valid
  norm := norm0530_valid
  time := time0530_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0531 : CellCertificate := {
  arc := arc077
  norm := norm0531
  time := time0531
  geometry := ⟨(89/160),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0531_valid : cell0531.Valid where
  arc := arc077_valid
  norm := norm0531_valid
  time := time0531_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0532 : CellCertificate := {
  arc := arc078
  norm := norm0532
  time := time0532
  geometry := ⟨(55937/100000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0532_valid : cell0532.Valid where
  arc := arc078_valid
  norm := norm0532_valid
  time := time0532_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0533 : CellCertificate := {
  arc := arc080
  norm := norm0533
  time := time0533
  geometry := ⟨(9/16),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0533_valid : cell0533.Valid where
  arc := arc080_valid
  norm := norm0533_valid
  time := time0533_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0534 : CellCertificate := {
  arc := arc082
  norm := norm0534
  time := time0534
  geometry := ⟨(28281/50000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0534_valid : cell0534.Valid where
  arc := arc082_valid
  norm := norm0534_valid
  time := time0534_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0535 : CellCertificate := {
  arc := arc084
  norm := norm0535
  time := time0535
  geometry := ⟨(91/160),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0535_valid : cell0535.Valid where
  arc := arc084_valid
  norm := norm0535_valid
  time := time0535_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0536 : CellCertificate := {
  arc := arc085
  norm := norm0536
  time := time0536
  geometry := ⟨(57187/100000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0536_valid : cell0536.Valid where
  arc := arc085_valid
  norm := norm0536_valid
  time := time0536_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0537 : CellCertificate := {
  arc := arc086
  norm := norm0537
  time := time0537
  geometry := ⟨(23/40),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0537_valid : cell0537.Valid where
  arc := arc086_valid
  norm := norm0537_valid
  time := time0537_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0538 : CellCertificate := {
  arc := arc087
  norm := norm0538
  time := time0538
  geometry := ⟨(14453/25000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0538_valid : cell0538.Valid where
  arc := arc087_valid
  norm := norm0538_valid
  time := time0538_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0539 : CellCertificate := {
  arc := arc088
  norm := norm0539
  time := time0539
  geometry := ⟨(93/160),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0539_valid : cell0539.Valid where
  arc := arc088_valid
  norm := norm0539_valid
  time := time0539_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
