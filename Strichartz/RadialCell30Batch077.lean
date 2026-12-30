module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch077
import all Strichartz.RadialEndpoint30NormBatch077
public import Strichartz.RadialAssembly30TimeBatch077
import all Strichartz.RadialAssembly30TimeBatch077

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0770 : CellCertificate := {
  arc := arc091
  norm := norm0770
  time := time0770
  geometry := ⟨(19/32),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0770_valid : cell0770.Valid where
  arc := arc091_valid
  norm := norm0770_valid
  time := time0770_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0771 : CellCertificate := {
  arc := arc093
  norm := norm0771
  time := time0771
  geometry := ⟨(3/5),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0771_valid : cell0771.Valid where
  arc := arc093_valid
  norm := norm0771_valid
  time := time0771_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0772 : CellCertificate := {
  arc := arc095
  norm := norm0772
  time := time0772
  geometry := ⟨(121/200),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0772_valid : cell0772.Valid where
  arc := arc095_valid
  norm := norm0772_valid
  time := time0772_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0773 : CellCertificate := {
  arc := arc097
  norm := norm0773
  time := time0773
  geometry := ⟨(61/100),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0773_valid : cell0773.Valid where
  arc := arc097_valid
  norm := norm0773_valid
  time := time0773_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0774 : CellCertificate := {
  arc := arc098
  norm := norm0774
  time := time0774
  geometry := ⟨(31/50),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0774_valid : cell0774.Valid where
  arc := arc098_valid
  norm := norm0774_valid
  time := time0774_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0775 : CellCertificate := {
  arc := arc100
  norm := norm0775
  time := time0775
  geometry := ⟨(63/100),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0775_valid : cell0775.Valid where
  arc := arc100_valid
  norm := norm0775_valid
  time := time0775_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0776 : CellCertificate := {
  arc := arc101
  norm := norm0776
  time := time0776
  geometry := ⟨(16/25),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0776_valid : cell0776.Valid where
  arc := arc101_valid
  norm := norm0776_valid
  time := time0776_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0777 : CellCertificate := {
  arc := arc102
  norm := norm0777
  time := time0777
  geometry := ⟨(33/50),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0777_valid : cell0777.Valid where
  arc := arc102_valid
  norm := norm0777_valid
  time := time0777_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0778 : CellCertificate := {
  arc := arc104
  norm := norm0778
  time := time0778
  geometry := ⟨(17/25),(802399/1000000),(953461/1000000),(169587/200000)⟩
  tangent := ⟨120303,25691,111916⟩
}
theorem cell0778_valid : cell0778.Valid where
  arc := arc104_valid
  norm := norm0778_valid
  time := time0778_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0779 : CellCertificate := {
  arc := arc105
  norm := norm0779
  time := time0779
  geometry := ⟨(37/50),(848991/1000000),(944323/1000000),(84617/100000)⟩
  tangent := ⟨118633,24922,112934⟩
}
theorem cell0779_valid : cell0779.Valid where
  arc := arc105_valid
  norm := norm0779_valid
  time := time0779_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
