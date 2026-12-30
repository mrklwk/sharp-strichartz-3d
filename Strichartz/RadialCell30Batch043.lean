module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch043
import all Strichartz.RadialEndpoint30NormBatch043
public import Strichartz.RadialAssembly30TimeBatch043
import all Strichartz.RadialAssembly30TimeBatch043

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0430 : CellCertificate := {
  arc := arc023
  norm := norm0430
  time := time0430
  geometry := ⟨(99/200),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0430_valid : cell0430.Valid where
  arc := arc023_valid
  norm := norm0430_valid
  time := time0430_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0431 : CellCertificate := {
  arc := arc025
  norm := norm0431
  time := time0431
  geometry := ⟨(199/400),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0431_valid : cell0431.Valid where
  arc := arc025_valid
  norm := norm0431_valid
  time := time0431_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0432 : CellCertificate := {
  arc := arc026
  norm := norm0432
  time := time0432
  geometry := ⟨(1/2),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0432_valid : cell0432.Valid where
  arc := arc026_valid
  norm := norm0432_valid
  time := time0432_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0433 : CellCertificate := {
  arc := arc027
  norm := norm0433
  time := time0433
  geometry := ⟨(12539/25000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0433_valid : cell0433.Valid where
  arc := arc027_valid
  norm := norm0433_valid
  time := time0433_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0434 : CellCertificate := {
  arc := arc028
  norm := norm0434
  time := time0434
  geometry := ⟨(6289/12500),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0434_valid : cell0434.Valid where
  arc := arc028_valid
  norm := norm0434_valid
  time := time0434_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0435 : CellCertificate := {
  arc := arc029
  norm := norm0435
  time := time0435
  geometry := ⟨(12617/25000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0435_valid : cell0435.Valid where
  arc := arc029_valid
  norm := norm0435_valid
  time := time0435_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0436 : CellCertificate := {
  arc := arc030
  norm := norm0436
  time := time0436
  geometry := ⟨(81/160),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0436_valid : cell0436.Valid where
  arc := arc030_valid
  norm := norm0436_valid
  time := time0436_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0437 : CellCertificate := {
  arc := arc031
  norm := norm0437
  time := time0437
  geometry := ⟨(50937/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0437_valid : cell0437.Valid where
  arc := arc031_valid
  norm := norm0437_valid
  time := time0437_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0438 : CellCertificate := {
  arc := arc033
  norm := norm0438
  time := time0438
  geometry := ⟨(41/80),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0438_valid : cell0438.Valid where
  arc := arc033_valid
  norm := norm0438_valid
  time := time0438_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0439 : CellCertificate := {
  arc := arc035
  norm := norm0439
  time := time0439
  geometry := ⟨(25781/50000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0439_valid : cell0439.Valid where
  arc := arc035_valid
  norm := norm0439_valid
  time := time0439_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
