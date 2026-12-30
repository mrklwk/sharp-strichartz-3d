module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch032
import all Strichartz.RadialEndpoint30NormBatch032
public import Strichartz.RadialAssembly30TimeBatch032
import all Strichartz.RadialAssembly30TimeBatch032

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0320 : CellCertificate := {
  arc := arc091
  norm := norm0320
  time := time0320
  geometry := ⟨(19/32),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0320_valid : cell0320.Valid where
  arc := arc091_valid
  norm := norm0320_valid
  time := time0320_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0321 : CellCertificate := {
  arc := arc093
  norm := norm0321
  time := time0321
  geometry := ⟨(3/5),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0321_valid : cell0321.Valid where
  arc := arc093_valid
  norm := norm0321_valid
  time := time0321_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0322 : CellCertificate := {
  arc := arc095
  norm := norm0322
  time := time0322
  geometry := ⟨(61/100),(397923/500000),(953363/1000000),(210153/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0322_valid : cell0322.Valid where
  arc := arc095_valid
  norm := norm0322_valid
  time := time0322_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0323 : CellCertificate := {
  arc := arc098
  norm := norm0323
  time := time0323
  geometry := ⟨(31/50),(397923/500000),(953363/1000000),(210153/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0323_valid : cell0323.Valid where
  arc := arc098_valid
  norm := norm0323_valid
  time := time0323_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0324 : CellCertificate := {
  arc := arc100
  norm := norm0324
  time := time0324
  geometry := ⟨(16/25),(397923/500000),(953363/1000000),(210153/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0324_valid : cell0324.Valid where
  arc := arc100_valid
  norm := norm0324_valid
  time := time0324_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0325 : CellCertificate := {
  arc := arc102
  norm := norm0325
  time := time0325
  geometry := ⟨(33/50),(397923/500000),(953363/1000000),(210153/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0325_valid : cell0325.Valid where
  arc := arc102_valid
  norm := norm0325_valid
  time := time0325_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0326 : CellCertificate := {
  arc := arc104
  norm := norm0326
  time := time0326
  geometry := ⟨(17/25),(397923/500000),(953363/1000000),(210153/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0326_valid : cell0326.Valid where
  arc := arc104_valid
  norm := norm0326_valid
  time := time0326_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0327 : CellCertificate := {
  arc := arc105
  norm := norm0327
  time := time0327
  geometry := ⟨(37/50),(42151/50000),(118069/125000),(41921/50000)⟩
  tangent := ⟨103252,18258,123423⟩
}
theorem cell0327_valid : cell0327.Valid where
  arc := arc105_valid
  norm := norm0327_valid
  time := time0327_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0328 : CellCertificate := {
  arc := arc106
  norm := norm0328
  time := time0328
  geometry := ⟨(4/5),(42151/50000),(118069/125000),(41921/50000)⟩
  tangent := ⟨103252,18258,123423⟩
}
theorem cell0328_valid : cell0328.Valid where
  arc := arc106_valid
  norm := norm0328_valid
  time := time0328_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0329 : CellCertificate := {
  arc := arc107
  norm := norm0329
  time := time0329
  geometry := ⟨1,(69/100),(930471/1000000),(210661/250000)⟩
  tangent := ⟨101678,17623,124625⟩
}
theorem cell0329_valid : cell0329.Valid where
  arc := arc107_valid
  norm := norm0329_valid
  time := time0329_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
