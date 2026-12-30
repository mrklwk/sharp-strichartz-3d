module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch037
import all Strichartz.RadialEndpoint30NormBatch037
public import Strichartz.RadialAssembly30TimeBatch037
import all Strichartz.RadialAssembly30TimeBatch037

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0370 : CellCertificate := {
  arc := arc056
  norm := norm0370
  time := time0370
  geometry := ⟨(54609/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0370_valid : cell0370.Valid where
  arc := arc056_valid
  norm := norm0370_valid
  time := time0370_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0371 : CellCertificate := {
  arc := arc057
  norm := norm0371
  time := time0371
  geometry := ⟨(6831/12500),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0371_valid : cell0371.Valid where
  arc := arc057_valid
  norm := norm0371_valid
  time := time0371_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0372 : CellCertificate := {
  arc := arc058
  norm := norm0372
  time := time0372
  geometry := ⟨(54687/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0372_valid : cell0372.Valid where
  arc := arc058_valid
  norm := norm0372_valid
  time := time0372_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0373 : CellCertificate := {
  arc := arc059
  norm := norm0373
  time := time0373
  geometry := ⟨(27363/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0373_valid : cell0373.Valid where
  arc := arc059_valid
  norm := norm0373_valid
  time := time0373_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0374 : CellCertificate := {
  arc := arc060
  norm := norm0374
  time := time0374
  geometry := ⟨(10953/20000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0374_valid : cell0374.Valid where
  arc := arc060_valid
  norm := norm0374_valid
  time := time0374_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0375 : CellCertificate := {
  arc := arc061
  norm := norm0375
  time := time0375
  geometry := ⟨(13701/25000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0375_valid : cell0375.Valid where
  arc := arc061_valid
  norm := norm0375_valid
  time := time0375_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0376 : CellCertificate := {
  arc := arc062
  norm := norm0376
  time := time0376
  geometry := ⟨(54843/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0376_valid : cell0376.Valid where
  arc := arc062_valid
  norm := norm0376_valid
  time := time0376_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0377 : CellCertificate := {
  arc := arc063
  norm := norm0377
  time := time0377
  geometry := ⟨(27441/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0377_valid : cell0377.Valid where
  arc := arc063_valid
  norm := norm0377_valid
  time := time0377_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0378 : CellCertificate := {
  arc := arc064
  norm := norm0378
  time := time0378
  geometry := ⟨(54921/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0378_valid : cell0378.Valid where
  arc := arc064_valid
  norm := norm0378_valid
  time := time0378_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0379 : CellCertificate := {
  arc := arc065
  norm := norm0379
  time := time0379
  geometry := ⟨(2747/5000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0379_valid : cell0379.Valid where
  arc := arc065_valid
  norm := norm0379_valid
  time := time0379_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
