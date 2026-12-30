module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch034
import all Strichartz.RadialEndpoint30NormBatch034
public import Strichartz.RadialAssembly30TimeBatch034
import all Strichartz.RadialAssembly30TimeBatch034

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0340 : CellCertificate := {
  arc := arc026
  norm := norm0340
  time := time0340
  geometry := ⟨(1/2),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0340_valid : cell0340.Valid where
  arc := arc026_valid
  norm := norm0340_valid
  time := time0340_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0341 : CellCertificate := {
  arc := arc027
  norm := norm0341
  time := time0341
  geometry := ⟨(12539/25000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0341_valid : cell0341.Valid where
  arc := arc027_valid
  norm := norm0341_valid
  time := time0341_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0342 : CellCertificate := {
  arc := arc028
  norm := norm0342
  time := time0342
  geometry := ⟨(6289/12500),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0342_valid : cell0342.Valid where
  arc := arc028_valid
  norm := norm0342_valid
  time := time0342_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0343 : CellCertificate := {
  arc := arc029
  norm := norm0343
  time := time0343
  geometry := ⟨(12617/25000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0343_valid : cell0343.Valid where
  arc := arc029_valid
  norm := norm0343_valid
  time := time0343_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0344 : CellCertificate := {
  arc := arc030
  norm := norm0344
  time := time0344
  geometry := ⟨(81/160),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0344_valid : cell0344.Valid where
  arc := arc030_valid
  norm := norm0344_valid
  time := time0344_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0345 : CellCertificate := {
  arc := arc031
  norm := norm0345
  time := time0345
  geometry := ⟨(50781/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0345_valid : cell0345.Valid where
  arc := arc031_valid
  norm := norm0345_valid
  time := time0345_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0346 : CellCertificate := {
  arc := arc032
  norm := norm0346
  time := time0346
  geometry := ⟨(50937/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0346_valid : cell0346.Valid where
  arc := arc032_valid
  norm := norm0346_valid
  time := time0346_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0347 : CellCertificate := {
  arc := arc033
  norm := norm0347
  time := time0347
  geometry := ⟨(51093/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0347_valid : cell0347.Valid where
  arc := arc033_valid
  norm := norm0347_valid
  time := time0347_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0348 : CellCertificate := {
  arc := arc034
  norm := norm0348
  time := time0348
  geometry := ⟨(41/80),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0348_valid : cell0348.Valid where
  arc := arc034_valid
  norm := norm0348_valid
  time := time0348_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0349 : CellCertificate := {
  arc := arc035
  norm := norm0349
  time := time0349
  geometry := ⟨(25781/50000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0349_valid : cell0349.Valid where
  arc := arc035_valid
  norm := norm0349_valid
  time := time0349_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
