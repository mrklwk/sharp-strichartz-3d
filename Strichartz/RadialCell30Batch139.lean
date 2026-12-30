module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch139
import all Strichartz.RadialEndpoint30NormBatch139
public import Strichartz.RadialAssembly30TimeBatch139
import all Strichartz.RadialAssembly30TimeBatch139

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1390 : CellCertificate := {
  arc := arc069
  norm := norm1390
  time := time1390
  geometry := ⟨(89/160),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1390_valid : cell1390.Valid where
  arc := arc069_valid
  norm := norm1390_valid
  time := time1390_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1391 : CellCertificate := {
  arc := arc078
  norm := norm1391
  time := time1391
  geometry := ⟨(9/16),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1391_valid : cell1391.Valid where
  arc := arc078_valid
  norm := norm1391_valid
  time := time1391_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1392 : CellCertificate := {
  arc := arc082
  norm := norm1392
  time := time1392
  geometry := ⟨(91/160),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1392_valid : cell1392.Valid where
  arc := arc082_valid
  norm := norm1392_valid
  time := time1392_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1393 : CellCertificate := {
  arc := arc085
  norm := norm1393
  time := time1393
  geometry := ⟨(23/40),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1393_valid : cell1393.Valid where
  arc := arc085_valid
  norm := norm1393_valid
  time := time1393_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1394 : CellCertificate := {
  arc := arc087
  norm := norm1394
  time := time1394
  geometry := ⟨(47/80),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1394_valid : cell1394.Valid where
  arc := arc087_valid
  norm := norm1394_valid
  time := time1394_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1395 : CellCertificate := {
  arc := arc091
  norm := norm1395
  time := time1395
  geometry := ⟨(3/5),(77799/100000),(475933/500000),(86611/100000)⟩
  tangent := ⟨131788,31182,105445⟩
}
theorem cell1395_valid : cell1395.Valid where
  arc := arc091_valid
  norm := norm1395_valid
  time := time1395_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1396 : CellCertificate := {
  arc := arc095
  norm := norm1396
  time := time1396
  geometry := ⟨(31/50),(80561/100000),(236663/250000),(107771/125000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1396_valid : cell1396.Valid where
  arc := arc095_valid
  norm := norm1396_valid
  time := time1396_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1397 : CellCertificate := {
  arc := arc100
  norm := norm1397
  time := time1397
  geometry := ⟨(16/25),(80561/100000),(236663/250000),(107771/125000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1397_valid : cell1397.Valid where
  arc := arc100_valid
  norm := norm1397_valid
  time := time1397_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1398 : CellCertificate := {
  arc := arc102
  norm := norm1398
  time := time1398
  geometry := ⟨(33/50),(80561/100000),(236663/250000),(107771/125000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1398_valid : cell1398.Valid where
  arc := arc102_valid
  norm := norm1398_valid
  time := time1398_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1399 : CellCertificate := {
  arc := arc104
  norm := norm1399
  time := time1399
  geometry := ⟨(17/25),(80561/100000),(236663/250000),(107771/125000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1399_valid : cell1399.Valid where
  arc := arc104_valid
  norm := norm1399_valid
  time := time1399_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
