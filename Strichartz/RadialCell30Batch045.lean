module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch045
import all Strichartz.RadialEndpoint30NormBatch045
public import Strichartz.RadialAssembly30TimeBatch045
import all Strichartz.RadialAssembly30TimeBatch045

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0450 : CellCertificate := {
  arc := arc048
  norm := norm0450
  time := time0450
  geometry := ⟨(27031/50000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0450_valid : cell0450.Valid where
  arc := arc048_valid
  norm := norm0450_valid
  time := time0450_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0451 : CellCertificate := {
  arc := arc049
  norm := norm0451
  time := time0451
  geometry := ⟨(27109/50000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0451_valid : cell0451.Valid where
  arc := arc049_valid
  norm := norm0451_valid
  time := time0451_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0452 : CellCertificate := {
  arc := arc051
  norm := norm0452
  time := time0452
  geometry := ⟨(87/160),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0452_valid : cell0452.Valid where
  arc := arc051_valid
  norm := norm0452_valid
  time := time0452_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0453 : CellCertificate := {
  arc := arc053
  norm := norm0453
  time := time0453
  geometry := ⟨(54453/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0453_valid : cell0453.Valid where
  arc := arc053_valid
  norm := norm0453_valid
  time := time0453_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0454 : CellCertificate := {
  arc := arc054
  norm := norm0454
  time := time0454
  geometry := ⟨(54531/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0454_valid : cell0454.Valid where
  arc := arc054_valid
  norm := norm0454_valid
  time := time0454_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0455 : CellCertificate := {
  arc := arc055
  norm := norm0455
  time := time0455
  geometry := ⟨(54609/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0455_valid : cell0455.Valid where
  arc := arc055_valid
  norm := norm0455_valid
  time := time0455_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0456 : CellCertificate := {
  arc := arc057
  norm := norm0456
  time := time0456
  geometry := ⟨(54687/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0456_valid : cell0456.Valid where
  arc := arc057_valid
  norm := norm0456_valid
  time := time0456_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0457 : CellCertificate := {
  arc := arc059
  norm := norm0457
  time := time0457
  geometry := ⟨(10953/20000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0457_valid : cell0457.Valid where
  arc := arc059_valid
  norm := norm0457_valid
  time := time0457_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0458 : CellCertificate := {
  arc := arc061
  norm := norm0458
  time := time0458
  geometry := ⟨(54843/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0458_valid : cell0458.Valid where
  arc := arc061_valid
  norm := norm0458_valid
  time := time0458_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0459 : CellCertificate := {
  arc := arc063
  norm := norm0459
  time := time0459
  geometry := ⟨(54921/100000),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0459_valid : cell0459.Valid where
  arc := arc063_valid
  norm := norm0459_valid
  time := time0459_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
