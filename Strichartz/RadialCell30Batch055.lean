module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch055
import all Strichartz.RadialEndpoint30NormBatch055
public import Strichartz.RadialAssembly30TimeBatch055
import all Strichartz.RadialAssembly30TimeBatch055

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0550 : CellCertificate := {
  arc := arc101
  norm := norm0550
  time := time0550
  geometry := ⟨(16/25),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0550_valid : cell0550.Valid where
  arc := arc101_valid
  norm := norm0550_valid
  time := time0550_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0551 : CellCertificate := {
  arc := arc102
  norm := norm0551
  time := time0551
  geometry := ⟨(33/50),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0551_valid : cell0551.Valid where
  arc := arc102_valid
  norm := norm0551_valid
  time := time0551_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0552 : CellCertificate := {
  arc := arc104
  norm := norm0552
  time := time0552
  geometry := ⟨(17/25),(798981/1000000),(953253/1000000),(843747/1000000)⟩
  tangent := ⟨109835,21012,118671⟩
}
theorem cell0552_valid : cell0552.Valid where
  arc := arc104_valid
  norm := norm0552_valid
  time := time0552_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0553 : CellCertificate := {
  arc := arc105
  norm := norm0553
  time := time0553
  geometry := ⟨(37/50),(52869/62500),(944343/1000000),(26301/31250)⟩
  tangent := ⟨108696,20526,119459⟩
}
theorem cell0553_valid : cell0553.Valid where
  arc := arc105_valid
  norm := norm0553_valid
  time := time0553_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0554 : CellCertificate := {
  arc := arc106
  norm := norm0554
  time := time0554
  geometry := ⟨(4/5),(52869/62500),(944343/1000000),(26301/31250)⟩
  tangent := ⟨108696,20526,119459⟩
}
theorem cell0554_valid : cell0554.Valid where
  arc := arc106_valid
  norm := norm0554_valid
  time := time0554_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0555 : CellCertificate := {
  arc := arc107
  norm := norm0555
  time := time0555
  geometry := ⟨1,(69/100),(930239/1000000),(846061/1000000)⟩
  tangent := ⟨108168,20300,119834⟩
}
theorem cell0555_valid : cell0555.Valid where
  arc := arc107_valid
  norm := norm0555_valid
  time := time0555_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0556 : CellCertificate := {
  arc := arc000
  norm := norm0556
  time := time0556
  geometry := ⟨(41/100),(22599/40000),(463851/500000),(173049/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0556_valid : cell0556.Valid where
  arc := arc000_valid
  norm := norm0556_valid
  time := time0556_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0557 : CellCertificate := {
  arc := arc009
  norm := norm0557
  time := time0557
  geometry := ⟨(87/200),(137393/250000),(955611/1000000),(873149/1000000)⟩
  tangent := ⟨108162,20297,119839⟩
}
theorem cell0557_valid : cell0557.Valid where
  arc := arc009_valid
  norm := norm0557_valid
  time := time0557_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0558 : CellCertificate := {
  arc := arc012
  norm := norm0558
  time := time0558
  geometry := ⟨(179/400),(137393/250000),(955611/1000000),(873149/1000000)⟩
  tangent := ⟨108162,20297,119839⟩
}
theorem cell0558_valid : cell0558.Valid where
  arc := arc012_valid
  norm := norm0558_valid
  time := time0558_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0559 : CellCertificate := {
  arc := arc014
  norm := norm0559
  time := time0559
  geometry := ⟨(23/50),(137393/250000),(955611/1000000),(873149/1000000)⟩
  tangent := ⟨108162,20297,119839⟩
}
theorem cell0559_valid : cell0559.Valid where
  arc := arc014_valid
  norm := norm0559_valid
  time := time0559_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
