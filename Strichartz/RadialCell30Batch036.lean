module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch036
import all Strichartz.RadialEndpoint30NormBatch036
public import Strichartz.RadialAssembly30TimeBatch036
import all Strichartz.RadialAssembly30TimeBatch036

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0360 : CellCertificate := {
  arc := arc046
  norm := norm0360
  time := time0360
  geometry := ⟨(43/80),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0360_valid : cell0360.Valid where
  arc := arc046_valid
  norm := norm0360_valid
  time := time0360_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0361 : CellCertificate := {
  arc := arc047
  norm := norm0361
  time := time0361
  geometry := ⟨(26953/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0361_valid : cell0361.Valid where
  arc := arc047_valid
  norm := norm0361_valid
  time := time0361_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0362 : CellCertificate := {
  arc := arc048
  norm := norm0362
  time := time0362
  geometry := ⟨(27031/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0362_valid : cell0362.Valid where
  arc := arc048_valid
  norm := norm0362_valid
  time := time0362_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0363 : CellCertificate := {
  arc := arc049
  norm := norm0363
  time := time0363
  geometry := ⟨(2707/5000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0363_valid : cell0363.Valid where
  arc := arc049_valid
  norm := norm0363_valid
  time := time0363_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0364 : CellCertificate := {
  arc := arc050
  norm := norm0364
  time := time0364
  geometry := ⟨(27109/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0364_valid : cell0364.Valid where
  arc := arc050_valid
  norm := norm0364_valid
  time := time0364_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0365 : CellCertificate := {
  arc := arc051
  norm := norm0365
  time := time0365
  geometry := ⟨(6787/12500),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0365_valid : cell0365.Valid where
  arc := arc051_valid
  norm := norm0365_valid
  time := time0365_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0366 : CellCertificate := {
  arc := arc052
  norm := norm0366
  time := time0366
  geometry := ⟨(87/160),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0366_valid : cell0366.Valid where
  arc := arc052_valid
  norm := norm0366_valid
  time := time0366_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0367 : CellCertificate := {
  arc := arc053
  norm := norm0367
  time := time0367
  geometry := ⟨(54453/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0367_valid : cell0367.Valid where
  arc := arc053_valid
  norm := norm0367_valid
  time := time0367_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0368 : CellCertificate := {
  arc := arc054
  norm := norm0368
  time := time0368
  geometry := ⟨(54531/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0368_valid : cell0368.Valid where
  arc := arc054_valid
  norm := norm0368_valid
  time := time0368_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0369 : CellCertificate := {
  arc := arc055
  norm := norm0369
  time := time0369
  geometry := ⟨(5457/10000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0369_valid : cell0369.Valid where
  arc := arc055_valid
  norm := norm0369_valid
  time := time0369_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
