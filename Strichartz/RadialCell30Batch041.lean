module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch041
import all Strichartz.RadialEndpoint30NormBatch041
public import Strichartz.RadialAssembly30TimeBatch041
import all Strichartz.RadialAssembly30TimeBatch041

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0410 : CellCertificate := {
  arc := arc096
  norm := norm0410
  time := time0410
  geometry := ⟨(121/200),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0410_valid : cell0410.Valid where
  arc := arc096_valid
  norm := norm0410_valid
  time := time0410_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0411 : CellCertificate := {
  arc := arc097
  norm := norm0411
  time := time0411
  geometry := ⟨(61/100),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0411_valid : cell0411.Valid where
  arc := arc097_valid
  norm := norm0411_valid
  time := time0411_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0412 : CellCertificate := {
  arc := arc098
  norm := norm0412
  time := time0412
  geometry := ⟨(123/200),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0412_valid : cell0412.Valid where
  arc := arc098_valid
  norm := norm0412_valid
  time := time0412_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0413 : CellCertificate := {
  arc := arc099
  norm := norm0413
  time := time0413
  geometry := ⟨(31/50),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0413_valid : cell0413.Valid where
  arc := arc099_valid
  norm := norm0413_valid
  time := time0413_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0414 : CellCertificate := {
  arc := arc100
  norm := norm0414
  time := time0414
  geometry := ⟨(63/100),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0414_valid : cell0414.Valid where
  arc := arc100_valid
  norm := norm0414_valid
  time := time0414_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0415 : CellCertificate := {
  arc := arc101
  norm := norm0415
  time := time0415
  geometry := ⟨(16/25),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0415_valid : cell0415.Valid where
  arc := arc101_valid
  norm := norm0415_valid
  time := time0415_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0416 : CellCertificate := {
  arc := arc102
  norm := norm0416
  time := time0416
  geometry := ⟨(13/20),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0416_valid : cell0416.Valid where
  arc := arc102_valid
  norm := norm0416_valid
  time := time0416_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0417 : CellCertificate := {
  arc := arc103
  norm := norm0417
  time := time0417
  geometry := ⟨(33/50),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0417_valid : cell0417.Valid where
  arc := arc103_valid
  norm := norm0417_valid
  time := time0417_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0418 : CellCertificate := {
  arc := arc104
  norm := norm0418
  time := time0418
  geometry := ⟨(17/25),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0418_valid : cell0418.Valid where
  arc := arc104_valid
  norm := norm0418_valid
  time := time0418_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0419 : CellCertificate := {
  arc := arc105
  norm := norm0419
  time := time0419
  geometry := ⟨(37/50),(168841/200000),(944453/1000000),(1679/2000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0419_valid : cell0419.Valid where
  arc := arc105_valid
  norm := norm0419_valid
  time := time0419_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
