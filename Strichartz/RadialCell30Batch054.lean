module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch054
import all Strichartz.RadialEndpoint30NormBatch054
public import Strichartz.RadialAssembly30TimeBatch054
import all Strichartz.RadialAssembly30TimeBatch054

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0540 : CellCertificate := {
  arc := arc089
  norm := norm0540
  time := time0540
  geometry := ⟨(58437/100000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0540_valid : cell0540.Valid where
  arc := arc089_valid
  norm := norm0540_valid
  time := time0540_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0541 : CellCertificate := {
  arc := arc090
  norm := norm0541
  time := time0541
  geometry := ⟨(47/80),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0541_valid : cell0541.Valid where
  arc := arc090_valid
  norm := norm0541_valid
  time := time0541_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0542 : CellCertificate := {
  arc := arc091
  norm := norm0542
  time := time0542
  geometry := ⟨(29531/50000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0542_valid : cell0542.Valid where
  arc := arc091_valid
  norm := norm0542_valid
  time := time0542_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0543 : CellCertificate := {
  arc := arc092
  norm := norm0543
  time := time0543
  geometry := ⟨(19/32),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0543_valid : cell0543.Valid where
  arc := arc092_valid
  norm := norm0543_valid
  time := time0543_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0544 : CellCertificate := {
  arc := arc093
  norm := norm0544
  time := time0544
  geometry := ⟨(59687/100000),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0544_valid : cell0544.Valid where
  arc := arc093_valid
  norm := norm0544_valid
  time := time0544_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0545 : CellCertificate := {
  arc := arc094
  norm := norm0545
  time := time0545
  geometry := ⟨(3/5),(767303/1000000),(957893/1000000),(212109/250000)⟩
  tangent := ⟨109826,21008,118677⟩
}
theorem cell0545_valid : cell0545.Valid where
  arc := arc094_valid
  norm := norm0545_valid
  time := time0545_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0546 : CellCertificate := {
  arc := arc095
  norm := norm0546
  time := time0546
  geometry := ⟨(121/200),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0546_valid : cell0546.Valid where
  arc := arc095_valid
  norm := norm0546_valid
  time := time0546_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0547 : CellCertificate := {
  arc := arc097
  norm := norm0547
  time := time0547
  geometry := ⟨(61/100),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0547_valid : cell0547.Valid where
  arc := arc097_valid
  norm := norm0547_valid
  time := time0547_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0548 : CellCertificate := {
  arc := arc098
  norm := norm0548
  time := time0548
  geometry := ⟨(31/50),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0548_valid : cell0548.Valid where
  arc := arc098_valid
  norm := norm0548_valid
  time := time0548_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0549 : CellCertificate := {
  arc := arc100
  norm := norm0549
  time := time0549
  geometry := ⟨(63/100),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0549_valid : cell0549.Valid where
  arc := arc100_valid
  norm := norm0549_valid
  time := time0549_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
