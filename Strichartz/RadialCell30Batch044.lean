module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch044
import all Strichartz.RadialEndpoint30NormBatch044
public import Strichartz.RadialAssembly30TimeBatch044
import all Strichartz.RadialAssembly30TimeBatch044

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0440 : CellCertificate := {
  arc := arc036
  norm := norm0440
  time := time0440
  geometry := ⟨(83/160),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0440_valid : cell0440.Valid where
  arc := arc036_valid
  norm := norm0440_valid
  time := time0440_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0441 : CellCertificate := {
  arc := arc037
  norm := norm0441
  time := time0441
  geometry := ⟨(52187/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0441_valid : cell0441.Valid where
  arc := arc037_valid
  norm := norm0441_valid
  time := time0441_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0442 : CellCertificate := {
  arc := arc038
  norm := norm0442
  time := time0442
  geometry := ⟨(21/40),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0442_valid : cell0442.Valid where
  arc := arc038_valid
  norm := norm0442_valid
  time := time0442_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0443 : CellCertificate := {
  arc := arc039
  norm := norm0443
  time := time0443
  geometry := ⟨(13203/25000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0443_valid : cell0443.Valid where
  arc := arc039_valid
  norm := norm0443_valid
  time := time0443_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0444 : CellCertificate := {
  arc := arc041
  norm := norm0444
  time := time0444
  geometry := ⟨(17/32),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0444_valid : cell0444.Valid where
  arc := arc041_valid
  norm := norm0444_valid
  time := time0444_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0445 : CellCertificate := {
  arc := arc043
  norm := norm0445
  time := time0445
  geometry := ⟨(53281/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0445_valid : cell0445.Valid where
  arc := arc043_valid
  norm := norm0445_valid
  time := time0445_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0446 : CellCertificate := {
  arc := arc044
  norm := norm0446
  time := time0446
  geometry := ⟨(53437/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0446_valid : cell0446.Valid where
  arc := arc044_valid
  norm := norm0446_valid
  time := time0446_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0447 : CellCertificate := {
  arc := arc045
  norm := norm0447
  time := time0447
  geometry := ⟨(53593/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0447_valid : cell0447.Valid where
  arc := arc045_valid
  norm := norm0447_valid
  time := time0447_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0448 : CellCertificate := {
  arc := arc046
  norm := norm0448
  time := time0448
  geometry := ⟨(43/80),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0448_valid : cell0448.Valid where
  arc := arc046_valid
  norm := norm0448_valid
  time := time0448_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0449 : CellCertificate := {
  arc := arc047
  norm := norm0449
  time := time0449
  geometry := ⟨(26953/50000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0449_valid : cell0449.Valid where
  arc := arc047_valid
  norm := norm0449_valid
  time := time0449_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
