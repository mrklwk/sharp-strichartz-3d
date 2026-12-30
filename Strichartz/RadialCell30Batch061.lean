module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch061
import all Strichartz.RadialEndpoint30NormBatch061
public import Strichartz.RadialAssembly30TimeBatch061
import all Strichartz.RadialAssembly30TimeBatch061

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0610 : CellCertificate := {
  arc := arc101
  norm := norm0610
  time := time0610
  geometry := ⟨(16/25),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0610_valid : cell0610.Valid where
  arc := arc101_valid
  norm := norm0610_valid
  time := time0610_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0611 : CellCertificate := {
  arc := arc102
  norm := norm0611
  time := time0611
  geometry := ⟨(33/50),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0611_valid : cell0611.Valid where
  arc := arc102_valid
  norm := norm0611_valid
  time := time0611_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0612 : CellCertificate := {
  arc := arc104
  norm := norm0612
  time := time0612
  geometry := ⟨(17/25),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0612_valid : cell0612.Valid where
  arc := arc104_valid
  norm := norm0612_valid
  time := time0612_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0613 : CellCertificate := {
  arc := arc105
  norm := norm0613
  time := time0613
  geometry := ⟨(37/50),(52917/62500),(944317/1000000),(105349/125000)⟩
  tangent := ⟨111528,21745,117515⟩
}
theorem cell0613_valid : cell0613.Valid where
  arc := arc105_valid
  norm := norm0613_valid
  time := time0613_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0614 : CellCertificate := {
  arc := arc106
  norm := norm0614
  time := time0614
  geometry := ⟨(4/5),(52917/62500),(944317/1000000),(105349/125000)⟩
  tangent := ⟨111528,21745,117515⟩
}
theorem cell0614_valid : cell0614.Valid where
  arc := arc106_valid
  norm := norm0614_valid
  time := time0614_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0615 : CellCertificate := {
  arc := arc107
  norm := norm0615
  time := time0615
  geometry := ⟨1,(69/100),(465109/500000),(847099/1000000)⟩
  tangent := ⟨109842,21015,118666⟩
}
theorem cell0615_valid : cell0615.Valid where
  arc := arc107_valid
  norm := norm0615_valid
  time := time0615_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0616 : CellCertificate := {
  arc := arc000
  norm := norm0616
  time := time0616
  geometry := ⟨(41/100),(557543/1000000),(94901/100000),(431893/500000)⟩
  tangent := ⟨104862,18917,122220⟩
}
theorem cell0616_valid : cell0616.Valid where
  arc := arc000_valid
  norm := norm0616_valid
  time := time0616_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0617 : CellCertificate := {
  arc := arc009
  norm := norm0617
  time := time0617
  geometry := ⟨(87/200),(275839/500000),(955907/1000000),(436993/500000)⟩
  tangent := ⟨109836,21012,118671⟩
}
theorem cell0617_valid : cell0617.Valid where
  arc := arc009_valid
  norm := norm0617_valid
  time := time0617_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0618 : CellCertificate := {
  arc := arc012
  norm := norm0618
  time := time0618
  geometry := ⟨(179/400),(275839/500000),(955907/1000000),(436993/500000)⟩
  tangent := ⟨109836,21012,118671⟩
}
theorem cell0618_valid : cell0618.Valid where
  arc := arc012_valid
  norm := norm0618_valid
  time := time0618_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0619 : CellCertificate := {
  arc := arc014
  norm := norm0619
  time := time0619
  geometry := ⟨(23/50),(275839/500000),(955907/1000000),(436993/500000)⟩
  tangent := ⟨109836,21012,118671⟩
}
theorem cell0619_valid : cell0619.Valid where
  arc := arc014_valid
  norm := norm0619_valid
  time := time0619_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
