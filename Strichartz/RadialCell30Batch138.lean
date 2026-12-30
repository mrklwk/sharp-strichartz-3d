module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch138
import all Strichartz.RadialEndpoint30NormBatch138
public import Strichartz.RadialAssembly30TimeBatch138
import all Strichartz.RadialAssembly30TimeBatch138

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1380 : CellCertificate := {
  arc := arc023
  norm := norm1380
  time := time1380
  geometry := ⟨(99/200),(178393/250000),(478867/500000),(436857/500000)⟩
  tangent := ⟨131664,31121,105510⟩
}
theorem cell1380_valid : cell1380.Valid where
  arc := arc023_valid
  norm := norm1380_valid
  time := time1380_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1381 : CellCertificate := {
  arc := arc025
  norm := norm1381
  time := time1381
  geometry := ⟨(1/2),(178393/250000),(478867/500000),(436857/500000)⟩
  tangent := ⟨131664,31121,105510⟩
}
theorem cell1381_valid : cell1381.Valid where
  arc := arc025_valid
  norm := norm1381_valid
  time := time1381_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1382 : CellCertificate := {
  arc := arc027
  norm := norm1382
  time := time1382
  geometry := ⟨(81/160),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1382_valid : cell1382.Valid where
  arc := arc027_valid
  norm := norm1382_valid
  time := time1382_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1383 : CellCertificate := {
  arc := arc031
  norm := norm1383
  time := time1383
  geometry := ⟨(41/80),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1383_valid : cell1383.Valid where
  arc := arc031_valid
  norm := norm1383_valid
  time := time1383_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1384 : CellCertificate := {
  arc := arc035
  norm := norm1384
  time := time1384
  geometry := ⟨(83/160),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1384_valid : cell1384.Valid where
  arc := arc035_valid
  norm := norm1384_valid
  time := time1384_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1385 : CellCertificate := {
  arc := arc037
  norm := norm1385
  time := time1385
  geometry := ⟨(21/40),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1385_valid : cell1385.Valid where
  arc := arc037_valid
  norm := norm1385_valid
  time := time1385_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1386 : CellCertificate := {
  arc := arc039
  norm := norm1386
  time := time1386
  geometry := ⟨(17/32),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1386_valid : cell1386.Valid where
  arc := arc039_valid
  norm := norm1386_valid
  time := time1386_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1387 : CellCertificate := {
  arc := arc043
  norm := norm1387
  time := time1387
  geometry := ⟨(43/80),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1387_valid : cell1387.Valid where
  arc := arc043_valid
  norm := norm1387_valid
  time := time1387_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1388 : CellCertificate := {
  arc := arc047
  norm := norm1388
  time := time1388
  geometry := ⟨(87/160),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1388_valid : cell1388.Valid where
  arc := arc047_valid
  norm := norm1388_valid
  time := time1388_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1389 : CellCertificate := {
  arc := arc053
  norm := norm1389
  time := time1389
  geometry := ⟨(11/20),(9423/12500),(477417/500000),(87117/100000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1389_valid : cell1389.Valid where
  arc := arc053_valid
  norm := norm1389_valid
  time := time1389_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
